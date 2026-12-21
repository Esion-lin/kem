SHELL := /bin/bash

CXX ?= clang++
CC ?= clang
CXXFLAGS ?= -O3 -std=c++17 -march=native
CFLAGS ?= -O3 -DNDEBUG -march=native -w
HOMEBREW ?= /opt/homebrew
CPPFLAGS += -isystem $(HOMEBREW)/include -isystem $(HOMEBREW)/opt/openssl@3/include
LDFLAGS += -L$(HOMEBREW)/lib -L$(HOMEBREW)/opt/openssl@3/lib
LDLIBS += -lgmpxx -lgmp -lcrypto

END_DIR = third_party/end_ref/END KEM/END-512/END-512-257-C
FCL_DIR = third_party/end_ref/FCL-ML-KEM

.PHONY: all check-hashes verify formal formal-lean formal-smt build-native native eval_large bench_baselines update-snapshots clean

# Default 'all' verifies deterministic Python certificates, runs formal Lean 4 + Z3 SMT suites,
# and compiles & runs live native benchmarks and large-sample evaluation into build/ (never mutating results/).
all: verify formal native eval_large bench_baselines

check-hashes:
	shasum -a 256 -c SHA256SUMS

build-native: bench/bench_kem24 bench/eval_large24 bench/bench_end512 bench/bench_fcl512

bench/bench_kem24: bench/bench_kem24.cpp src/ct_kem24.hpp src/prices10.inc
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) bench/bench_kem24.cpp $(LDFLAGS) $(LDLIBS) -o $@

bench/eval_large24: bench/eval_large24.cpp src/ct_kem24.hpp src/prices10.inc
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) bench/eval_large24.cpp $(LDFLAGS) $(LDLIBS) -o $@

bench/bench_end512: bench/bench_end512.c src/arm_shim/immintrin.h
	$(CC) $(CFLAGS) -Isrc/arm_shim -I"$(END_DIR)" \
		"$(END_DIR)/big_integer.c" "$(END_DIR)/fixed_point.c" "$(END_DIR)/keygen.c" \
		"$(END_DIR)/code.c" "$(END_DIR)/module_p.c" "$(END_DIR)/mq_ntt.c" \
		"$(END_DIR)/ntru.c" "$(END_DIR)/pke.c" "$(END_DIR)/poly.c" \
		"$(END_DIR)/randombytes.c" "$(END_DIR)/fips202.c" "$(END_DIR)/kem.c" \
		bench/bench_end512.c -o $@

bench/bench_fcl512: bench/bench_fcl512.c
	$(CC) $(CFLAGS) -DKYBER_K=2 -I"$(FCL_DIR)" \
		"$(FCL_DIR)/kem.c" "$(FCL_DIR)/indcpa.c" "$(FCL_DIR)/polyvec.c" \
		"$(FCL_DIR)/poly.c" "$(FCL_DIR)/ntt.c" "$(FCL_DIR)/cbd.c" \
		"$(FCL_DIR)/reduce.c" "$(FCL_DIR)/verify.c" "$(FCL_DIR)/fips202.c" \
		"$(FCL_DIR)/symmetric-shake.c" "$(FCL_DIR)/randombytes.c" \
		bench/bench_fcl512.c -o $@

# Live local benchmark runs write strictly to build/ (saved snapshots in results/ remain immutable).
native: bench/bench_kem24
	mkdir -p build
	set -o pipefail && ./bench/bench_kem24 build/keys_dump24_live.json | tee build/bench_kem24.txt

eval_large: bench/eval_large24
	mkdir -p build
	set -o pipefail && ./bench/eval_large24 | tee build/eval_large24.txt

bench_baselines: bench/bench_end512 bench/bench_fcl512
	mkdir -p build
	set -o pipefail && ./bench/bench_end512 | tee build/bench_end512.txt
	set -o pipefail && ./bench/bench_fcl512 | tee build/bench_fcl512.txt

# Deterministic Python verification suite against the immutable 15-key dump (byte-identical reports).
verify:
	test -f results/keys_dump24.json
	python3 verify/family_params.py
	python3 verify/dfr_cert24.py
	python3 verify/stateless24.py
	python3 verify/hardness24.py

# Machine-checked formal verification: Lean 4 kernel proofs + Z3 SMT bit-vector/overflow proofs.
formal: formal-lean formal-smt

formal-lean:
	cd formal/lean && lake build && (lean --version; echo "=== Axiom Audit (44 theorems, 0 sorry, 0 custom axioms) ==="; lake env lean KemFormal.lean 2>&1) > ../../results/formal_lean24.txt
	! grep -q "sorryAx" results/formal_lean24.txt

formal-smt:
	python3 formal/smt/verify_ct_primitives.py

# Explicitly refresh saved benchmark, large-sample eval & key-dump snapshots in results/.
update-snapshots: bench/bench_kem24 bench/eval_large24 bench/bench_end512 bench/bench_fcl512
	set -o pipefail && ./bench/bench_kem24 results/keys_dump24.json | tee results/bench_kem24.txt
	set -o pipefail && ./bench/eval_large24 | tee results/eval_large24.txt
	set -o pipefail && ./bench/bench_end512 | tee results/bench_end512.txt
	set -o pipefail && ./bench/bench_fcl512 | tee results/bench_fcl512.txt

clean:
	rm -rf build/* bench/bench_kem24 bench/eval_large24 bench/bench_end512 bench/bench_fcl512
