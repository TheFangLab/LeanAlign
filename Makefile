SHELL := /usr/bin/env bash

LEAN_SYSROOT ?= /home/fangli/projects/math/lean-4.37.0-rc2-linux
UV           ?= /home/fangli/.local/bin/uv
PYTHON_BASE  ?= /home/fangli/miniconda3/bin/python3
VENV_DIR     := $(CURDIR)/python/.venv

.PHONY: all lean lean-verify c-build c-test c-asan py-install py-test bench test clean distclean

all: lean c-build py-install

lean:
	source scripts/env.sh && lake build && lake build leanalign_test

lean-verify: lean
	source scripts/env.sh && .lake/build/bin/leanalign_test
	source scripts/env.sh && lake env lean LeanAlignTest/AxiomAudit.lean
	source scripts/env.sh && lake env leanchecker LeanAlign

c-build: lean
	./scripts/ensure_leanrt_pic.sh
	cmake -S c -B c/build -DCMAKE_BUILD_TYPE=Release -DLEAN_SYSROOT="$(LEAN_SYSROOT)"
	cmake --build c/build -j

c-test: c-build
	ctest --test-dir c/build --output-on-failure -V

c-asan: lean
	./scripts/ensure_leanrt_pic.sh
	cmake -S c -B c/build-asan -DCMAKE_BUILD_TYPE=RelWithDebInfo -DLEANALIGN_SANITIZE=ON -DLEAN_SYSROOT="$(LEAN_SYSROOT)"
	cmake --build c/build-asan -j
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
		ctest --test-dir c/build-asan --output-on-failure -V

py-install: c-build
	@if [ ! -x "$(VENV_DIR)/bin/python" ]; then \
		UV_LINK_MODE=copy "$(UV)" venv "$(VENV_DIR)" --python "$(PYTHON_BASE)"; \
	fi
	rm -rf python/build python/leanalign.egg-info
	UV_LINK_MODE=copy LEAN_SYSROOT="$(LEAN_SYSROOT)" "$(UV)" pip install --python "$(VENV_DIR)/bin/python" setuptools pytest edlib parasail pywfa
	UV_LINK_MODE=copy LEAN_SYSROOT="$(LEAN_SYSROOT)" "$(UV)" pip install --python "$(VENV_DIR)/bin/python" --no-build-isolation ./python

py-test: py-install
	"$(VENV_DIR)/bin/pytest" -v python/tests

bench: py-install
	./c/build/bench_native
	./c/build/bench_m4_long_reads
	"$(VENV_DIR)/bin/python" benchmarks/bench_vs_edlib_parasail.py
	"$(VENV_DIR)/bin/python" benchmarks/bench_m4_long_reads.py

test: lean-verify c-test c-asan py-test

clean:
	rm -rf .lake c/build c/build-asan python/build python/dist python/*.egg-info python/leanalign/*.so* "$(VENV_DIR)"

distclean: clean
	rm -rf .cache
