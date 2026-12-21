CXX ?= g++
CXXFLAGS ?= -std=gnu++17 -O2 -Wall -Wextra -Wconversion -Wshadow
PYTHON ?= python3
SAN = -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie

.PHONY: all check contest-check contest-full sanitize range-check range-full native-check native-full
all: build/solve build/editorial

build:
	mkdir -p $@

build/%: contest/%.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@

build/%-san: contest/%.cpp | build
	$(CXX) $(CXXFLAGS) $(SAN) $< -o $@

contest-check: all
	$(PYTHON) tests/contest.py

contest-full: all
	$(PYTHON) tests/contest.py --depth 8 --random 1000

sanitize: build/solve-san build/editorial-san build/native-san build/range-baselines-san build/hybrid-san
	build/native-san
	build/range-baselines-san
	build/hybrid-san
	$(PYTHON) tests/contest.py --no-python --depth 5 --random 200 --cpp build/solve-san --baseline build/editorial-san

range-check:
	$(PYTHON) tests/range_index.py

range-full:
	$(PYTHON) tests/range_index.py --depth 7 --max-power 11 --sampled 100

NATIVE = tests/native.cpp range/index.hpp range/packed_bits.hpp

build/native: $(NATIVE) | build
	$(CXX) $(CXXFLAGS) $< -o $@

build/native-san: $(NATIVE) | build
	$(CXX) $(CXXFLAGS) $(SAN) $< -o $@

native-check: build/native
	build/native
	$(PYTHON) bench/native.py --check
	$(PYTHON) bench/native.py

native-full: build/native
	build/native --full

BASELINES = tests/range_baselines.cpp bench/range_baselines.hpp range/index.hpp range/packed_bits.hpp

.PHONY: range-baselines-check range-baselines-full
build/range-baselines: $(BASELINES) | build
	$(CXX) $(CXXFLAGS) $< -o $@

build/range-baselines-san: $(BASELINES) | build
	$(CXX) $(CXXFLAGS) $(SAN) $< -o $@

range-baselines-check: build/range-baselines
	build/range-baselines
	$(PYTHON) bench/crossover.py --check
	$(PYTHON) bench/crossover_spots.py
	$(PYTHON) bench/crossover.py

range-baselines-full: build/range-baselines
	build/range-baselines --full

HYBRID = tests/hybrid.cpp range/hybrid.hpp range/index.hpp range/packed_bits.hpp

.PHONY: hybrid-check hybrid-full
build/hybrid-test: $(HYBRID) | build
	$(CXX) $(CXXFLAGS) $< -o $@

build/hybrid-san: $(HYBRID) | build
	$(CXX) $(CXXFLAGS) $(SAN) $< -o $@

hybrid-check: build/hybrid-test
	build/hybrid-test
	$(PYTHON) bench/hybrid.py --check
	$(PYTHON) bench/hybrid.py

hybrid-full: build/hybrid-test
	build/hybrid-test --full

check: contest-check range-check native-check range-baselines-check hybrid-check

PEEL_GEOMETRY = tests/peel_geometry.cpp range/peel_geometry.hpp range/index.hpp range/packed_bits.hpp
build/peel-geometry: $(PEEL_GEOMETRY) | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/peel-geometry-san: $(PEEL_GEOMETRY) | build
	$(CXX) $(CXXFLAGS) $(SAN) $< -o $@
.PHONY: peel-geometry-check peel-geometry-sanitize
peel-geometry-check: build/peel-geometry
	build/peel-geometry
peel-geometry-sanitize: build/peel-geometry-san
	build/peel-geometry-san
check: peel-geometry-check
sanitize: peel-geometry-sanitize

PEEL_TREE = tests/peel_tree.cpp range/peel_tree.hpp range/peel_geometry.hpp range/index.hpp range/packed_bits.hpp
build/peel-tree: $(PEEL_TREE) | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/peel-tree-san: $(PEEL_TREE) | build
	$(CXX) $(CXXFLAGS) $(SAN) $< -o $@
.PHONY: peel-tree-check peel-tree-sanitize
peel-tree-check: build/peel-tree
	build/peel-tree
peel-tree-sanitize: build/peel-tree-san
	build/peel-tree-san
check: peel-tree-check
sanitize: peel-tree-sanitize

CHRONO = tests/chronological.cpp range/chronological.hpp range/peel_tree.hpp range/peel_geometry.hpp range/index.hpp range/packed_bits.hpp
build/chronological: $(CHRONO) | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/chronological-san: $(CHRONO) | build
	$(CXX) $(CXXFLAGS) $(SAN) $< -o $@
.PHONY: chronological-check chronological-sanitize
chronological-check: build/chronological
	build/chronological
chronological-sanitize: build/chronological-san
	build/chronological-san
check: chronological-check
sanitize: chronological-sanitize
build/chrono-counts: bench/chrono_counts.cpp $(filter %.hpp,$(CHRONO)) | build
	$(CXX) $(CXXFLAGS) $< -o $@
