#!/usr/bin/bash

# WARNING: this script is intended for running in docker!
python /benchmark/benchmark_amplitude.py \
       --root /workspace \
       --benchmark_root /workspace/iso/benchmark_amplitude_small \
       -o /benchmark/result/amplitude_small \
       --meta_path /benchmark/benchmark-meta-data/ \
       --start 1 \
       --end 5 \
       --step 2 \
       --qubit_numbers 5 \
       --experiments qft
