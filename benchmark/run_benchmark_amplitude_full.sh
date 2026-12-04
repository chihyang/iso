#!/usr/bin/bash

# WARNING: this script is intended for running in docker!
python /benchmark/benchmark_amplitude.py \
       --root /workspace \
       --benchmark_root /workspace/iso/benchmark_full_amplitude \
       -o /benchmark/result/full_amplitude \
       --meta_path /benchmark/benchmark-meta-data/ \
       --start 1 \
       --end \
       20000 \
       20000 \
       20000 \
       20000 \
       20000 \
       20000 \
       1024 \
       16384 \
       16384 \
       20000 \
       20000 \
       256 \
       64 \
       16384 \
       16 \
       --step \
       1000 \
       1000 \
       1000 \
       1000 \
       1000 \
       1000 \
       50 \
       800 \
       800 \
       1000 \
       1000 \
       12 \
       3 \
       800 \
       1 \
       --qubit_numbers \
       32 \
       15 \
       16 \
       15 \
       32 \
       28 \
       10 \
       14 \
       14 \
       21 \
       32 \
       8 \
       6 \
       14 \
       4 \
       --experiments \
       had-last-qubit \
       bell-state \
       casc-had-first-bell \
       casc-had-last-bell \
       para-n-had-last-ten-qubit-bell \
       para-n-had-last-n-bell \
       para-n-ten-qubit-bell \
       para-two-n-bell-state \
       casc-two-n-bell-state \
       deutsch-jozsa-is-even-simplified \
       had-last-dj-even \
       simon \
       mcx \
       qft \
       grover
