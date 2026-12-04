#!/usr/bin/env python3
"""Benchmark selected-amplitude retrieval while varying the requested count."""

import argparse
import csv
import logging
import math
import os
import resource
import shlex
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, NoReturn, Optional, Sequence, TextIO, Union

import matplotlib.pyplot as plt
from matplotlib.backends.backend_pdf import PdfPages
from tqdm import tqdm


METRICS = [
    "iso-to-perpl",
    "perpl-to-fgg",
    "iso-amplitude-simulation",
    "iso-to-fgg",
    "iso-amplitude-fgg-simulation",
    "qiskit-amplitude-simulation",
    "qsim-amplitude-simulation",
    "qtorch-simulation",
    "qtorch-simulation-full",
    "quimb-mps-amplitude-simulation",
    "quimb-perm-mps-amplitude-simulation",
    "quimb-amplitude-simulation",
]

PLOT_SERIES = [
    ("FGG simulation", ["iso-to-fgg", "iso-amplitude-fgg-simulation"], "tab:red"),
    (
        "FGG simulation through PERPL",
        ["iso-to-perpl", "perpl-to-fgg", "iso-amplitude-simulation"],
        "tab:orange",
    ),
    ("Qiskit", ["qiskit-amplitude-simulation"], "tab:green"),
    ("qsim", ["qsim-amplitude-simulation"], "tab:blue"),
    ("qTorch", ["qtorch-simulation-full"], "tab:purple"),
    ("quimb MPS", ["quimb-mps-amplitude-simulation"], "tab:cyan"),
    ("quimb PermMPS", ["quimb-perm-mps-amplitude-simulation"], "tab:brown"),
    ("quimb", ["quimb-amplitude-simulation"], "tab:olive"),
]


@dataclass(frozen=True)
class IncrementalBenchmarkConfig:
    root: Path
    benchmark_root: Path
    output_path: Path
    metadata_path: Path
    figure_name: str
    log_path: str
    experiments: List[str]
    qubit_numbers: List[int]
    starts: List[int]
    ends: List[int]
    steps: List[int]
    time_limit: float
    memory_limit: float
    qtorch_repetitions: int
    dry_run: bool


@dataclass(frozen=True)
class ExperimentSpec:
    experiment: str
    experiment_id: int
    qubit_number: int
    start: int
    end: int
    step: int


@dataclass(frozen=True)
class ToolPaths:
    cases: Path
    iso: Path
    perplc: Path
    sum_product: Path
    racket: str
    qtorch: str


@dataclass(frozen=True)
class CasePaths:
    root: Path
    stem: str
    iso: Path
    qiskit: Path
    qsim: Path
    qtorch: Path
    quimb_mps: Path
    quimb_perm_mps: Path
    quimb: Path
    ppl: Path
    ppl_json: Path
    iso_text: Path
    fgg_json: Path
    fgg_text: Path
    qiskit_text: Path
    qsim_text: Path
    qtorch_text: Path
    quimb_mps_text: Path
    quimb_perm_mps_text: Path
    quimb_text: Path


@dataclass(frozen=True)
class CommandResult:
    elapsed: float
    succeeded: bool


def fail(message: str) -> NoReturn:
    raise SystemExit(f"Error: {message}")


def expand_experiment_values(values: List[int], count: int, argument: str) -> List[int]:
    if len(values) == 1:
        return values * count
    if len(values) != count:
        fail(f"{argument} must have one value or one value per experiment")
    return values


def get_safe_memory_limit(ratio: float = 0.95) -> float:
    try:
        page_size = os.sysconf("SC_PAGE_SIZE")
        page_count = os.sysconf("SC_PHYS_PAGES")
    except (ValueError, OSError):
        return 1.0
    return page_size * page_count * ratio / 1024**3


def limit_resources(memory_gb: float) -> None:
    max_bytes = int(memory_gb * 1024**3)
    resource.setrlimit(resource.RLIMIT_AS, (max_bytes, max_bytes))


def amplitude_numbers(spec: ExperimentSpec) -> range:
    return range(spec.start, spec.end + 1, spec.step)


def csv_path(config: IncrementalBenchmarkConfig, experiment: str) -> Path:
    return config.output_path / f"{experiment}.csv"


def metadata_experiment_id(
    config: IncrementalBenchmarkConfig,
    experiment: str,
    qubit_number: int,
) -> int:
    metadata_file = config.metadata_path / f"{experiment}.csv"
    if not metadata_file.is_file():
        fail(f"missing experiment metadata: {metadata_file}")
    with metadata_file.open(newline="") as source:
        reader = csv.DictReader(source)
        required = ["experiment-id", "qubit-number"]
        missing = [
            column
            for column in required
            if reader.fieldnames is None or column not in reader.fieldnames
        ]
        if missing:
            fail(f"metadata is missing columns in {metadata_file}: {missing}")
        matching_rows = [row for row in reader if row.get("qubit-number") == str(qubit_number)]
    if not matching_rows:
        fail(
            f"qubit number {qubit_number} is not available for {experiment} "
            f"in {metadata_file}"
        )
    if len(matching_rows) > 1:
        fail(
            f"qubit number {qubit_number} is ambiguous for {experiment} "
            f"in {metadata_file}"
        )
    value = matching_rows[0].get("experiment-id", "")
    try:
        experiment_id = int(value)
    except (TypeError, ValueError):
        fail(
            f"invalid experiment-id for qubit number {qubit_number} "
            f"in {metadata_file}: {value!r}"
        )
    if experiment_id < 0:
        fail(
            f"experiment-id must be nonnegative for qubit number {qubit_number} "
            f"in {metadata_file}: {experiment_id}"
        )
    return experiment_id


def experiment_specs(config: IncrementalBenchmarkConfig) -> List[ExperimentSpec]:
    return [
        ExperimentSpec(
            experiment=experiment,
            experiment_id=metadata_experiment_id(config, experiment, qubit_number),
            qubit_number=qubit_number,
            start=start,
            end=end,
            step=step,
        )
        for experiment, qubit_number, start, end, step in zip(
            config.experiments,
            config.qubit_numbers,
            config.starts,
            config.ends,
            config.steps,
        )
    ]


def validate_config(config: IncrementalBenchmarkConfig) -> ToolPaths:
    list_lengths = {
        len(config.experiments),
        len(config.qubit_numbers),
        len(config.starts),
        len(config.ends),
        len(config.steps),
    }
    if len(list_lengths) != 1:
        fail("--experiments, --qubit_numbers, --start, --end, and --step must have the same length")
    if any(qubit_number <= 0 for qubit_number in config.qubit_numbers):
        fail("--qubit_numbers values must be > 0")
    if any(start <= 0 for start in config.starts):
        fail("--start values must be > 0")
    if any(end < start for start, end in zip(config.starts, config.ends)):
        fail("each --end value must be >= its corresponding --start value")
    if any(step <= 0 for step in config.steps):
        fail("--step values must be > 0")
    if config.time_limit <= 0:
        fail("--time_limit must be > 0")
    if config.memory_limit <= 0:
        fail("--memory_limit must be > 0")
    if config.qtorch_repetitions <= 0:
        fail("--qtorch_repetitions must be > 0")
    if not config.experiments:
        fail("--experiments cannot be empty")
    if len(set(config.experiments)) != len(config.experiments):
        fail("--experiments contains duplicates")
    if not config.figure_name:
        fail("--figure_name cannot be empty")
    if not config.log_path:
        fail("--log cannot be empty")
    if config.benchmark_root.exists() and not config.benchmark_root.is_dir():
        fail(f"--benchmark_root is not a directory: {config.benchmark_root}")
    if config.output_path.exists() and not config.output_path.is_dir():
        fail(f"--output_path is not a directory: {config.output_path}")
    if not config.metadata_path.is_dir():
        fail(f"--meta_path is not a directory: {config.metadata_path}")
    experiment_specs(config)

    iso_root = config.root / "iso"
    perpl_root = config.root / "perpl"
    paths = {
        "cases": iso_root / "benchmark" / "case-generator" / "cases.rkt",
        "iso": iso_root / "iso-exe",
        "perplc": perpl_root / "perplc",
        "sum_product": perpl_root / "fggs" / "bin" / "sum_product.py",
    }
    for name, path in paths.items():
        if not path.is_file():
            fail(f"missing {name}: {path}")

    racket = shutil.which("racket")
    qtorch = shutil.which("qtorch")
    if racket is None:
        fail("'racket' not found in PATH")
    if qtorch is None:
        fail("'qtorch' not found in PATH")

    return ToolPaths(
        cases=paths["cases"],
        iso=paths["iso"],
        perplc=paths["perplc"],
        sum_product=paths["sum_product"],
        racket=racket,
        qtorch=qtorch,
    )


def configure_logging(output_path: Path, log_path: str, dry_run: bool) -> None:
    handlers: List[logging.Handler] = []
    if dry_run:
        handlers.append(logging.StreamHandler())
    else:
        log_base = Path(log_path)
        if not log_base.is_absolute():
            log_base = output_path / log_base
        log_base.parent.mkdir(parents=True, exist_ok=True)
        timestamp = time.strftime("%Y-%m-%d_%H-%M-%S")
        timestamped_log_path = log_base.parent / f"{log_base.name}-{timestamp}.log"
        handlers.append(logging.FileHandler(timestamped_log_path, mode="w"))
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s.%(msecs)03d %(levelname)-8s %(message)s",
        datefmt="%Y-%m-%d_%H:%M:%S",
        handlers=handlers,
    )


def printable_command(command: Sequence[Union[str, Path]]) -> str:
    return shlex.join(str(part) for part in command)


def generate_cases(
    amplitude_number: int,
    experiments: Sequence[str],
    config: IncrementalBenchmarkConfig,
    tools: ToolPaths,
) -> None:
    destination = config.benchmark_root / f"benchmark_amplitude_{amplitude_number}"
    command = [
        tools.racket,
        tools.cases,
        "-d",
        destination,
        "--amplitude",
        str(amplitude_number),
    ]
    command.extend(part for experiment in experiments for part in ("++bench", experiment))
    logging.info("Generate amplitudes=%d: %s", amplitude_number, printable_command(command))
    if config.dry_run:
        return
    try:
        result = subprocess.run(command, stderr=subprocess.PIPE, text=True, check=False)
    except OSError as error:
        fail(f"could not run case generator: {error}")
    if result.returncode != 0:
        fail(f"case generation failed for amplitudes={amplitude_number}\n{result.stderr}")


def select_case_paths(
    amplitude_number: int,
    experiment: str,
    experiment_id: int,
    config: IncrementalBenchmarkConfig,
) -> CasePaths:
    generated_root = config.benchmark_root / f"benchmark_amplitude_{amplitude_number}"
    case_root = generated_root / experiment
    iso_dir = case_root / "iso-amplitude"
    case_number = experiment_id + 1
    pattern = f"{experiment}-{case_number}-*.iso"
    matches = sorted(iso_dir.glob(pattern))
    if len(matches) != 1:
        descriptions = ", ".join(str(path) for path in matches) or "none"
        fail(f"expected exactly one case matching {iso_dir / pattern}; found: {descriptions}")

    iso_file = matches[0]
    stem = iso_file.stem

    def generated(directory: str, suffix: str) -> Path:
        path = case_root / directory / f"{stem}{suffix}"
        if not path.is_file():
            fail(f"missing generated input: {path}")
        return path

    def result(directory: str, suffix: str) -> Path:
        return case_root / directory / f"{stem}{suffix}"

    return CasePaths(
        root=case_root,
        stem=stem,
        iso=iso_file,
        qiskit=generated("qiskit-amplitude", ".py"),
        qsim=generated("qsim-amplitude", ".py"),
        qtorch=result("qtorch", ".sim"),
        quimb_mps=generated("quimb-mps-amplitude", ".py"),
        quimb_perm_mps=generated("quimb-perm-mps-amplitude", ".py"),
        quimb=generated("quimb-amplitude", ".py"),
        ppl=result("ppl", ".ppl"),
        ppl_json=result("json", ".json"),
        iso_text=result("iso-amplitude-text", ".txt"),
        fgg_json=result("iso-fgg", ".json"),
        fgg_text=result("iso-fgg-amplitude-text", ".txt"),
        qiskit_text=result("qiskit-amplitude-text", ".txt"),
        qsim_text=result("qsim-amplitude-text", ".txt"),
        qtorch_text=result("qtorch-text", ".txt"),
        quimb_mps_text=result("quimb-mps-amplitude-text", ".txt"),
        quimb_perm_mps_text=result("quimb-perm-mps-amplitude-text", ".txt"),
        quimb_text=result("quimb-amplitude-text", ".txt"),
    )


def run_timed_command(
    metric: str,
    command: Sequence[Union[str, Path]],
    output_path: Optional[Path],
    config: IncrementalBenchmarkConfig,
) -> CommandResult:
    command_strings = [str(part) for part in command]
    pretty = printable_command(command)
    if output_path is not None:
        pretty += f" > {shlex.quote(str(output_path))}"
    logging.info("%s: %s", metric, pretty)
    if config.dry_run:
        return CommandResult(0.0, True)

    output: Optional[TextIO] = None
    if output_path is not None:
        try:
            output_path.parent.mkdir(parents=True, exist_ok=True)
            output = output_path.open("w")
        except OSError as error:
            logging.error("%s could not open its output: %s", metric, error)
            return CommandResult(0.0, False)

    start = time.perf_counter()
    try:
        completed = subprocess.run(
            command_strings,
            stdout=output,
            stderr=subprocess.PIPE,
            text=True,
            timeout=config.time_limit * 60,
            preexec_fn=lambda: limit_resources(config.memory_limit),
            check=False,
        )
        elapsed = time.perf_counter() - start
        if completed.returncode != 0:
            logging.error("%s failed with status %d\n%s", metric, completed.returncode, completed.stderr)
            return CommandResult(elapsed, False)
        if completed.stderr:
            logging.warning("%s wrote to stderr:\n%s", metric, completed.stderr)
        return CommandResult(elapsed, True)
    except subprocess.TimeoutExpired as error:
        elapsed = time.perf_counter() - start
        logging.error("%s timed out after %.3f seconds: %s", metric, elapsed, error)
        return CommandResult(elapsed, False)
    except OSError as error:
        elapsed = time.perf_counter() - start
        logging.error("%s could not run: %s", metric, error)
        return CommandResult(elapsed, False)
    except Exception as error:
        elapsed = time.perf_counter() - start
        logging.error("%s raised an exception: %s", metric, error)
        return CommandResult(elapsed, False)
    finally:
        if output is not None:
            output.close()


def benchmark_one_amplitude(
    amplitude_number: int,
    experiment: str,
    experiment_id: int,
    qubit_number: int,
    config: IncrementalBenchmarkConfig,
    tools: ToolPaths,
    inactive_metrics: set[str],
    qtorch_average: Optional[float],
    progress,
) -> Dict[str, Union[str, int, float]]:
    paths = select_case_paths(amplitude_number, experiment, experiment_id, config)
    result_paths = [
        paths.ppl,
        paths.ppl_json,
        paths.iso_text,
        paths.fgg_json,
        paths.fgg_text,
        paths.qiskit_text,
        paths.qsim_text,
        paths.qtorch_text,
        paths.quimb_mps_text,
        paths.quimb_perm_mps_text,
        paths.quimb_text,
    ]
    for path in result_paths:
        path.parent.mkdir(parents=True, exist_ok=True)

    row: Dict[str, Union[str, int, float]] = {
        "experiment": experiment,
        "qubit-number": qubit_number,
        "amplitude-number": amplitude_number,
    }

    def run(
        metric: str,
        command: Sequence[Union[str, Path]],
        output_path: Optional[Path],
        dependencies: Sequence[str] = (),
    ) -> bool:
        if metric in inactive_metrics or any(dependency in inactive_metrics for dependency in dependencies):
            row[metric] = ""
            inactive_metrics.add(metric)
            progress.update(1)
            return False
        result = run_timed_command(metric, command, output_path, config)
        if result.succeeded:
            row[metric] = result.elapsed
            progress.update(1)
            return True
        row[metric] = ""
        inactive_metrics.add(metric)
        progress.update(1)
        return False

    run("iso-to-perpl", [tools.iso, "perpl", paths.iso, "-o", paths.ppl], None)
    run("perpl-to-fgg", [tools.perplc, "-s", paths.ppl], paths.ppl_json, ["iso-to-perpl"])
    run(
        "iso-amplitude-simulation",
        [sys.executable, tools.sum_product, "--amplitude", str(amplitude_number), paths.ppl_json, "-d"],
        paths.iso_text,
        ["perpl-to-fgg"],
    )
    run("iso-to-fgg", [tools.iso, "fgg", "-c", paths.iso, "-o", paths.fgg_json], None)
    run(
        "iso-amplitude-fgg-simulation",
        [sys.executable, tools.sum_product, "--amplitude", str(amplitude_number), paths.fgg_json, "-d"],
        paths.fgg_text,
        ["iso-to-fgg"],
    )
    run("qiskit-amplitude-simulation", [sys.executable, paths.qiskit], paths.qiskit_text)
    run("qsim-amplitude-simulation", [sys.executable, paths.qsim], paths.qsim_text)
    if qtorch_average is not None:
        row["qtorch-simulation"] = qtorch_average
        computed_amplitudes = min(amplitude_number, 2**qubit_number)
        row["qtorch-simulation-full"] = qtorch_average * computed_amplitudes
    else:
        row["qtorch-simulation"] = ""
        row["qtorch-simulation-full"] = ""
    run("quimb-mps-amplitude-simulation", [sys.executable, paths.quimb_mps], paths.quimb_mps_text)
    run(
        "quimb-perm-mps-amplitude-simulation",
        [sys.executable, paths.quimb_perm_mps],
        paths.quimb_perm_mps_text,
    )
    run("quimb-amplitude-simulation", [sys.executable, paths.quimb], paths.quimb_text)
    return row


def benchmark_qtorch(
    spec: ExperimentSpec,
    config: IncrementalBenchmarkConfig,
    tools: ToolPaths,
) -> Optional[float]:
    paths = select_case_paths(spec.start, spec.experiment, spec.experiment_id, config)
    if not paths.qtorch.is_file():
        logging.warning("qTorch input is unavailable for experiment=%s", spec.experiment)
        return None
    logging.info(
        "Benchmark qTorch experiment=%s, repetitions=%d",
        spec.experiment,
        config.qtorch_repetitions,
    )
    elapsed_times: List[float] = []
    for repetition in range(1, config.qtorch_repetitions + 1):
        metric = f"qtorch-simulation ({repetition}/{config.qtorch_repetitions})"
        result = run_timed_command(metric, [tools.qtorch, paths.qtorch], paths.qtorch_text, config)
        if not result.succeeded:
            logging.error(
                "qTorch failed for experiment=%s on repetition %d/%d",
                spec.experiment,
                repetition,
                config.qtorch_repetitions,
            )
            return None
        elapsed_times.append(result.elapsed)
    average = sum(elapsed_times) / len(elapsed_times)
    logging.info("qTorch experiment=%s, average=%.6f seconds", spec.experiment, average)
    return average


def backup_existing_output(path: Path) -> None:
    if not path.exists():
        return
    index = 0
    while True:
        suffix = ".old" if index == 0 else f".old.{index}"
        destination = path.with_suffix(path.suffix + suffix)
        if not destination.exists():
            path.rename(destination)
            logging.info("Renamed existing output %s to %s", path, destination)
            return
        index += 1


def parse_csv_float(value: Optional[str]) -> float:
    if value is None or value.strip() == "":
        return float("nan")
    try:
        return float(value)
    except ValueError:
        return float("nan")


def draw_experiment_graph(
    axis,
    config: IncrementalBenchmarkConfig,
    experiment: str,
    qubit_number: int,
) -> None:
    data_path = csv_path(config, experiment)
    with data_path.open(newline="") as source:
        reader = csv.DictReader(source)
        fieldnames = reader.fieldnames
        if fieldnames is None:
            fail(f"CSV has no header: {data_path}")
        required = ["amplitude-number"]
        required.extend(column for _, columns, _ in PLOT_SERIES for column in columns)
        missing = [column for column in required if column not in fieldnames]
        if missing:
            fail(f"missing graph columns in {data_path}: {missing}")
        rows = list(reader)

    if not rows:
        fail(f"CSV contains no benchmark rows: {data_path}")

    x_values = [parse_csv_float(row.get("amplitude-number")) for row in rows]
    for label, columns, color in PLOT_SERIES:
        y_values: List[float] = []
        for row in rows:
            values = [parse_csv_float(row.get(column)) for column in columns]
            y_values.append(float("nan") if any(math.isnan(value) for value in values) else sum(values))
        axis.plot(
            x_values,
            y_values,
            label=label,
            color=color,
            linewidth=1.2,
            marker="o",
            markersize=2.8,
        )

    axis.set_yscale("log")
    axis.set_xlabel("Number of amplitudes")
    axis.set_title(f"{experiment}, {qubit_number} qubits")
    axis.grid(True, which="both", alpha=0.15)


def chunk_experiment_specs(
    specs: Sequence[tuple[str, int]],
    size: int = 6,
) -> List[List[tuple[str, int]]]:
    return [list(specs[i : i + size]) for i in range(0, len(specs), size)]


def make_page_axes(count: int):
    rows = max(1, (count + 1) // 2)
    figure, axes = plt.subplots(rows, 2, figsize=(12, 4 * rows), constrained_layout=False)
    axes_list = list(axes.flat) if hasattr(axes, "flat") else [axes]
    return figure, axes_list


def make_graph_page(
    config: IncrementalBenchmarkConfig,
    specs: Sequence[tuple[str, int]],
):
    figure, axes_list = make_page_axes(len(specs))
    legend_handles = []
    legend_labels = []

    for index, (experiment, qubit_number) in enumerate(specs):
        axis = axes_list[index]
        draw_experiment_graph(axis, config, experiment, qubit_number)
        if index % 2 == 0:
            axis.set_ylabel("Running time (seconds)")
        if not legend_handles:
            legend_handles, legend_labels = axis.get_legend_handles_labels()

    for axis in axes_list[len(specs) :]:
        axis.axis("off")

    figure.suptitle(
        "Simulation times while varying the number of requested amplitudes.",
        fontsize=12,
    )
    figure.tight_layout(rect=(0.02, 0.14, 0.98, 0.96))
    if legend_handles and legend_labels:
        figure.legend(
            legend_handles,
            legend_labels,
            loc="lower center",
            bbox_to_anchor=(0.5, 0.025),
            ncol=3,
            frameon=False,
        )
    return figure


def generate_graph(config: IncrementalBenchmarkConfig) -> Path:
    figure_path = Path(config.figure_name)
    if not figure_path.is_absolute():
        figure_path = config.output_path / figure_path
    figure_path.parent.mkdir(parents=True, exist_ok=True)
    specs = [(spec.experiment, spec.qubit_number) for spec in experiment_specs(config)]
    with PdfPages(figure_path) as pdf:
        for chunk in chunk_experiment_specs(specs, size=6):
            figure = make_graph_page(config, chunk)
            pdf.savefig(figure)
            plt.close(figure)
    return figure_path


def run_benchmark(config: IncrementalBenchmarkConfig, tools: ToolPaths) -> None:
    specs = experiment_specs(config)
    generation_jobs: Dict[int, List[str]] = {}
    for spec in specs:
        for amplitude_number in amplitude_numbers(spec):
            generation_jobs.setdefault(amplitude_number, []).append(spec.experiment)

    for amplitude_number in tqdm(
        sorted(generation_jobs),
        desc="Generate",
        unit="case",
    ):
        generate_cases(amplitude_number, generation_jobs[amplitude_number], config, tools)

    if config.dry_run:
        logging.info("Dry run finished after listing generation commands")
        return

    config.output_path.mkdir(parents=True, exist_ok=True)
    fields = ["experiment", "qubit-number", "amplitude-number", *METRICS]
    data_paths: List[Path] = []
    for spec in specs:
        data_path = csv_path(config, spec.experiment)
        data_paths.append(data_path)
        backup_existing_output(data_path)
        inactive_metrics: set[str] = set()
        qtorch_average = benchmark_qtorch(spec, config, tools)
        with data_path.open("w", newline="") as output:
            writer = csv.DictWriter(output, fieldnames=fields)
            writer.writeheader()
            output.flush()
            with tqdm(
                total=len(amplitude_numbers(spec)) * 10,
                desc=f"Benchmark {spec.experiment}",
                unit="command",
            ) as progress:
                for amplitude_number in amplitude_numbers(spec):
                    logging.info(
                        "Benchmark experiment=%s amplitudes=%d",
                        spec.experiment,
                        amplitude_number,
                    )
                    row = benchmark_one_amplitude(
                        amplitude_number,
                        spec.experiment,
                        spec.experiment_id,
                        spec.qubit_number,
                        config,
                        tools,
                        inactive_metrics,
                        qtorch_average,
                        progress,
                    )
                    writer.writerow(row)
                    output.flush()

    figure_path = generate_graph(config)
    for data_path in data_paths:
        print(f"Wrote: {data_path}")
    print(f"Wrote: {figure_path}")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Benchmark simulators while varying the number of requested amplitudes",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    parser.add_argument("--root", default="/workspace", help="Workspace root containing iso and perpl")
    parser.add_argument(
        "--benchmark_root",
        default="benchmark_amplitude",
        help="Directory for generated cases and simulator output",
    )
    parser.add_argument("-o", "--output_path", default="benchmark_result", help="CSV and graph output directory")
    parser.add_argument(
        "--figure_name",
        default="benchmark_amplitude.pdf",
        help="Combined graph PDF filename; relative paths are placed under --output_path",
    )
    parser.add_argument("--log", default="log", dest="log_path", help="Log basename")
    parser.add_argument(
        "--experiments",
        nargs="+",
        required=True,
        help="Benchmark experiment names accepted by cases.rkt",
    )
    parser.add_argument(
        "--qubit_numbers",
        nargs="+",
        required=True,
        type=int,
        help="Physical qubit counts corresponding positionally to --experiments",
    )
    parser.add_argument(
        "--meta_path",
        default="benchmark-meta-data",
        help="Directory containing per-experiment metadata CSV files",
    )
    parser.add_argument(
        "--start",
        type=int,
        nargs="+",
        default=[1],
        help="First requested amplitude count for each experiment",
    )
    parser.add_argument(
        "--end",
        type=int,
        nargs="+",
        default=[1000],
        help="Inclusive upper amplitude count for each experiment",
    )
    parser.add_argument(
        "--step",
        type=int,
        nargs="+",
        default=[50],
        help="Amplitude-count increment for each experiment",
    )
    parser.add_argument(
        "-t",
        "--time_limit",
        type=float,
        default=5,
        metavar="<minutes>",
        help="Time limit per command in minutes",
    )
    parser.add_argument(
        "-m",
        "--memory_limit",
        type=float,
        default=get_safe_memory_limit(),
        metavar="<gigabytes>",
        help="Memory limit per command in GB",
    )
    parser.add_argument(
        "--qtorch_repetitions",
        type=int,
        default=10,
        metavar="<number>",
        help="Number of qTorch runs to average once per experiment",
    )
    parser.add_argument("-d", "--dry_run", action="store_true", help="Print generation commands without running them")
    return parser


def main() -> None:
    args = build_parser().parse_args()
    experiment_count = len(args.experiments)
    config = IncrementalBenchmarkConfig(
        root=Path(args.root).resolve(),
        benchmark_root=Path(args.benchmark_root).resolve(),
        output_path=Path(args.output_path).resolve(),
        metadata_path=Path(args.meta_path).resolve(),
        figure_name=args.figure_name,
        log_path=args.log_path,
        experiments=args.experiments,
        qubit_numbers=args.qubit_numbers,
        starts=expand_experiment_values(args.start, experiment_count, "--start"),
        ends=expand_experiment_values(args.end, experiment_count, "--end"),
        steps=expand_experiment_values(args.step, experiment_count, "--step"),
        time_limit=args.time_limit,
        memory_limit=args.memory_limit,
        qtorch_repetitions=args.qtorch_repetitions,
        dry_run=args.dry_run,
    )
    tools = validate_config(config)
    configure_logging(config.output_path, config.log_path, config.dry_run)
    run_benchmark(config, tools)


if __name__ == "__main__":
    main()
