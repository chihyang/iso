#!/usr/bin/bash

# WARNING: this script is intended for running in docker!
python /benchmark/benchmark_amplitude.py \
       --root /workspace \
       --benchmark_root /workspace/iso/benchmark_small_amplitude \
       -o /benchmark/result/small_amplitude \
       --meta_path /benchmark/benchmark-meta-data/ \
       --start 1 \
       --end 5 \
       --step 2 \
       --qubit_numbers 14 \
       --experiments qft
