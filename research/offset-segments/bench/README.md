# Measurements: whole-array scores

These runs measure the KOI solvers only. For arbitrary endpoints and rational prices, see the [five-method range comparison](CROSSOVER.md) and [original packed-versus-explicit experiment](../range/NATIVE.md#measurements).

Linux x86-64, AMD EPYC 9V45 96-Core Processor, one logical CPU (2), GCC 14.2.0 (`-std=gnu++17 -O2` plus warnings), CPython 3.12.16. Cloud host, no exclusive-core or fixed-frequency guarantee. Five trials per cell, rotating process order. The generator and verification run in separate processes outside timing. File redirection on a memory-backed filesystem; no explicit cache flush. Each timed trial starts a fresh process, reads all input, constructs the index, performs the queries, writes every answer, then exits. Values are **median wall ms / maximum observed RSS MiB** (Linux wait4, KiB divided by 1024). The OS high-water mark can include process-launch overhead inherited from the Python driver. It is not a measurement of live algorithmic storage. Ratio = editorial C++ median / linear C++ median. The single-query run includes input parsing, startup and output: it is **not** a pure construction time.

## Official KOI suite

The public [KOI 2025 archive](https://assets.koi.or.kr/koi/2025/2/tests/seqquery.zip) (SHA-256 `4d562f81dab3349e0f2af7649899153bdf097fff34e475cdf6c707397052c670`) contains 154 pairs and the subtask mapping. Size: 1,357,333,423 bytes compressed, 3,063,004,016 uncompressed. [official.py](official.py) verifies the archive digest and mapping, then decompresses one input/answer pair at a time outside the timer. Every solver's complete output was compared **byte for byte** with every official answer. Nothing was sent to a judge and the third-party archive is not included here.

All three programs matched **154/154** cases (41,481,902 input elements, 132,005,433 answers per program across distinct cases). Both C++ programs repeated the entire suite once under ASan+UBSan without diagnostics. For timing, 142 cases used one process per program, the 12 cases at both maxima used five rotating trials per program, giving 202 processes per program. All-program order rotates across cases too. The table covers **all** jointly maximum-size official cases, not a selection. The largest observed RSS for the entire official suite was 39.6 / 39.9 / 286.6 MiB respectively. Wall times are noisy: for instance, the linear C++ program had a 411.65 ms trial on case 102 and the Python program a 2721.25 ms trial on case 88.

| Official ID | Linear C++ | KOI C++ | Python | C++ ratio |
|:------------|-----------:|--------:|-------:|----------:|
| 81 | 41.35 / 20.5 | 65.78 / 16.8 | 824.89 / 164.8 | 1.59× |
| 88 | 47.27 / 20.5 | 88.64 / 16.9 | 1212.42 / 216.7 | 1.88× |
| 95 | 204.43 / 30.8 | 252.03 / 35.8 | 2139.87 / 268.0 | 1.23× |
| 102 | 168.53 / 32.4 | 203.24 / 39.9 | 1900.89 / 274.6 | 1.21× |
| 109 | 38.90 / 20.5 | 67.54 / 16.8 | 662.59 / 135.7 | 1.74× |
| 116 | 43.46 / 20.6 | 77.26 / 16.9 | 740.28 / 194.5 | 1.78× |
| 123 | 210.61 / 35.5 | 252.87 / 35.8 | 2164.29 / 267.8 | 1.20× |
| 130 | 168.31 / 39.6 | 193.45 / 39.9 | 1913.78 / 286.6 | 1.15× |
| 136 | 65.68 / 30.1 | 102.88 / 32.2 | 1024.12 / 281.4 | 1.57× |
| 142 | 63.18 / 24.5 | 103.28 / 32.2 | 1011.93 / 236.4 | 1.63× |
| 148 | 56.97 / 25.4 | 93.26 / 24.5 | 978.78 / 245.6 | 1.64× |
| 154 | 58.30 / 20.7 | 98.41 / 24.5 | 946.36 / 221.0 | 1.69× |

Raw logs: [optimized](official.json), [sanitized](official-san.json). To repeat locally after building the solvers:

```sh
make -B all build/solve-san build/editorial-san
curl -fL https://assets.koi.or.kr/koi/2025/2/tests/seqquery.zip -o build/seqquery.zip
python3 bench/official.py build/seqquery.zip --cpu 2 --output build/official.json
python3 bench/official.py build/seqquery.zip --cpu 2 --sanitizers --max-trials 1 --output build/official-san.json
python3 bench/official.py --report bench/official.json
python3 bench/official.py --report bench/official-san.json
```

## Eight generated stress families

N = 1,000,000, Q = 1,000,000

| Data | Linear C++ | KOI C++ | Python | C++ ratio |
|:-----|-----------:|--------:|-------:|----------:|
| uniform | 78.42 / 20.5 | 187.26 / 16.8 | 944.71 / 208.5 | 2.39× |
| increasing | 189.89 / 32.4 | 209.24 / 39.9 | 2056.39 / 229.1 | 1.10× |
| decreasing | 258.75 / 39.6 | 328.82 / 39.9 | 2132.59 / 286.6 | 1.27× |
| alternating | 60.00 / 20.5 | 92.75 / 16.8 | 840.25 / 190.4 | 1.55× |
| plateau | 48.79 / 20.5 | 71.95 / 16.8 | 1013.22 / 236.4 | 1.47× |
| positive | 57.94 / 20.5 | 81.97 / 16.8 | 1025.52 / 236.4 | 1.41× |
| pyramid | 143.01 / 32.4 | 183.22 / 47.6 | 1595.73 / 265.2 | 1.28× |
| near_ties | 47.03 / 20.5 | 72.32 / 16.8 | 1004.82 / 236.4 | 1.54× |

N = 1,000,000, Q = 1

| Data | Linear C++ | KOI C++ | Python | C++ ratio |
|:-----|-----------:|--------:|-------:|----------:|
| uniform | 40.55 / 20.5 | 145.20 / 16.8 | 633.63 / 208.4 | 3.58× |
| increasing | 26.07 / 32.4 | 69.79 / 39.8 | 699.00 / 229.0 | 2.68× |
| decreasing | 29.06 / 39.6 | 64.35 / 39.8 | 646.51 / 286.6 | 2.21× |
| alternating | 31.03 / 20.5 | 70.19 / 16.8 | 698.71 / 190.4 | 2.26× |
| plateau | 28.14 / 20.5 | 53.01 / 16.8 | 840.06 / 236.4 | 1.88× |
| positive | 26.62 / 20.5 | 61.38 / 16.8 | 878.15 / 236.4 | 2.31× |
| pyramid | 31.17 / 32.4 | 71.99 / 47.4 | 907.00 / 265.2 | 2.31× |
| near_ties | 23.65 / 20.5 | 48.75 / 16.8 | 742.67 / 236.4 | 2.06× |

All timed outputs matched by SHA-256, including the separate sanitizer builds on the maximum-size inputs. The checker independently recomputed seven queries per large input with a scalar nonempty Kadane scan, and the sole query for each Q = 1 input. This is not exhaustive verification of every large output. On this host the linear C++ program was faster on all eight measured cases, but often used *more* memory. The Python program was slower than both compiled programs. These samples do not imply a judge result, a bound on worst-case time in seconds, or that timings transfer to other processors. The comparison is to [our editorial implementation](../contest/editorial.cpp), not to a third-party submission.

## Reproduce the generated inputs

From the result directory, on Linux with GNU Make, g++ and Python 3. Choose an allowed CPU number, or omit `--cpu 2` to skip pinning. Use an empty build directory or `make -B` after changing flags. The files under `build/` are throwaways; these commands do not overwrite the archived results.

```sh
make -B all
python3 bench/run.py --trials 5 --cpu 2 --output build/full.json
python3 bench/run.py --trials 5 --q 1 --cpu 2 --output build/build-dominated.json
make sanitize
python3 bench/run.py --trials 1 --sanitizers --cpu 2 --output build/sanitized.json
python3 bench/report.py --check
python3 bench/report.py
```

[Generator](generate.py), seeds 260718739 for inputs and 260718740 for shifts, with forced endpoints, zero and neighboring values. Cases: uniform random; increasing/decreasing arithmetic progressions with one active length per integer step in the progression of negated entries; alternating ±10⁹; all −10⁹; all 10⁹; a peaked array whose top k entries are consecutive for each k; nearly constant large values with sparse unit perturbations. The last case concentrates half its queries near the cancellation price. Large nearly equal slopes exercise wide products.

The archived [full](full.json), [one-query](build-dominated.json) and [instrumented](sanitized.json) JSON logs include raw wall/CPU/RSS readings and exact SHA-256 digests of the solver sources, inputs and outputs. The report script checks dimensions, trial counts, current source digests, the 28 published table rows and agreement of synthetic full and sanitizer I/O hashes. It validates consistency of the five logs without rerunning the benchmark or redownloading the KOI archive. To compare a new run, compare the input and output digest for each matching case, not the entire JSON. The sanitizer runs used AddressSanitizer and UndefinedBehaviorSanitizer with nonrecovering errors. Leak detection was disabled because the local environment restricts process inspection. The Makefile does not disable it.
