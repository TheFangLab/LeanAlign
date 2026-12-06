#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_SYSROOT="${LEAN_SYSROOT:-/home/fangli/projects/math/lean-4.37.0-rc2-linux}"
CACHE_DIR="${REPO_ROOT}/.cache/leanrt-build"
OUT_LIB="${CACHE_DIR}/libleanrt_pic.a"

if [[ -f "${OUT_LIB}" ]]; then
    exit 0
fi

mkdir -p "${CACHE_DIR}"

if [[ ! -d "${CACHE_DIR}/lean4/src/util" ]]; then
    rm -rf "${CACHE_DIR}/lean4"
    git clone --depth 1 --filter=blob:none --sparse --branch v4.37.0-rc2 \
        https://github.com/leanprover/lean4.git "${CACHE_DIR}/lean4"
    (cd "${CACHE_DIR}/lean4" && git sparse-checkout set src/runtime src/include src/util)
fi

if [[ ! -d "${CACHE_DIR}/mimalloc/src" ]]; then
    rm -rf "${CACHE_DIR}/mimalloc"
    git clone --depth 1 --branch v3.4.5 \
        https://github.com/microsoft/mimalloc.git "${CACHE_DIR}/mimalloc"
fi

if [[ ! -d "${CACHE_DIR}/libuv/include" ]]; then
    rm -rf "${CACHE_DIR}/libuv"
    git clone --depth 1 --filter=blob:none --sparse --branch v1.53.0 \
        https://github.com/libuv/libuv.git "${CACHE_DIR}/libuv"
    (cd "${CACHE_DIR}/libuv" && git sparse-checkout set include)
fi

OBJ_DIR="${CACHE_DIR}/objs"
rm -rf "${OBJ_DIR}"
mkdir -p "${OBJ_DIR}/uv" "${CACHE_DIR}/gen_include"
printf '#pragma once\n#define LEAN_GITHASH "97c12b4b3a30da846df0acb6ea9bedffa21428ea"\n' > "${CACHE_DIR}/gen_include/githash.h"

CXX_BIN="${CXX:-g++}"
AR_BIN="${AR:-ar}"

COMMON_FLAGS=(
    -std=c++20
    -O3
    -DNDEBUG
    -fPIC
    -ftls-model=initial-exec
    -fvisibility=hidden
    -ffunction-sections
    -fdata-sections
    -ffp-contract=off
    -fstack-clash-protection
    -Wno-attributes
    -Wno-unused-result
    -DLEAN_MULTI_THREAD
    -DLEAN_EXPORTING
    -DLEAN_BUILD_TYPE="Release"
    -I"${LEAN_SYSROOT}/include"
    -I"${CACHE_DIR}/gen_include"
    -I"${CACHE_DIR}/lean4/src"
    -I"${CACHE_DIR}/libuv/include"
)

RUNTIME_DIR="${CACHE_DIR}/lean4/src/runtime"
RUNTIME_SRCS=(
    debug.cpp
    thread.cpp
    mpz.cpp
    utf8.cpp
    object.cpp
    apply.cpp
    exception.cpp
    interrupt.cpp
    memory.cpp
    stackinfo.cpp
    compact.cpp
    init_module.cpp
    io.cpp
    hash.cpp
    byteslice.cpp
    platform.cpp
    alloc.cpp
    allocprof.cpp
    sharecommon.cpp
    stack_overflow.cpp
    process.cpp
    object_ref.cpp
    mpn.cpp
    mutex.cpp
    libuv.cpp
    uv/net_addr.cpp
    uv/event_loop.cpp
    uv/timer.cpp
    uv/tcp.cpp
    uv/udp.cpp
    uv/dns.cpp
    uv/system.cpp
    uv/signal.cpp
    uv/process.cpp
    openssl.cpp
    cadical.cpp
)

PIDS=()
OBJS=()
for rel in "${RUNTIME_SRCS[@]}"; do
    obj="${OBJ_DIR}/${rel%.cpp}.o"
    OBJS+=("${obj}")
    "${CXX_BIN}" "${COMMON_FLAGS[@]}" -c "${RUNTIME_DIR}/${rel}" -o "${obj}" &
    PIDS+=("$!")
done

MIMALLOC_OBJ="${OBJ_DIR}/mimalloc.o"
OBJS+=("${MIMALLOC_OBJ}")
"${CXX_BIN}" "${COMMON_FLAGS[@]}" \
    -DMI_SHARED_LIB \
    -DMI_SHARED_LIB_EXPORT \
    -DMI_WIN_NOREDIRECT \
    -DMI_MAX_ALIGN_SIZE=8 \
    -DMI_SECURE=0 \
    -fno-semantic-interposition \
    -Wno-unused-function \
    -I"${CACHE_DIR}/mimalloc/include" \
    -I"${CACHE_DIR}/mimalloc/src" \
    -c "${RUNTIME_DIR}/mimalloc.cpp" -o "${MIMALLOC_OBJ}" &
PIDS+=("$!")

for pid in "${PIDS[@]}"; do
    wait "${pid}"
done

"${AR_BIN}" rcs "${OUT_LIB}" "${OBJS[@]}"
echo "Built PIC Lean runtime archive: ${OUT_LIB}"
