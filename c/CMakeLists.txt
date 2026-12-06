cmake_minimum_required(VERSION 3.16)
project(leanalign LANGUAGES C CXX)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

option(LEANALIGN_ENABLE_LTO "Enable cross-module Link-Time Optimization (-flto)" ON)
option(LEANALIGN_SANITIZE "Enable AddressSanitizer and UndefinedBehaviorSanitizer" OFF)
option(LEANALIGN_BUILD_TESTS "Build C and C++ test executables" ON)

set(LEAN_SYSROOT "/home/fangli/projects/math/lean-4.37.0-rc2-linux"
    CACHE PATH "Path to Lean 4.37.0-rc2 toolchain sysroot")
set(LEANALIGN_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/.."
    CACHE PATH "Path to LeanAlign Lake workspace root")
set(LEANRT_PIC_LIB "${LEANALIGN_ROOT}/.cache/leanrt-build/libleanrt_pic.a"
    CACHE FILEPATH "Path to PIC-compiled Lean 4.37.0-rc2 runtime archive")

if(NOT EXISTS "${LEANRT_PIC_LIB}")
    execute_process(
        COMMAND "${LEANALIGN_ROOT}/scripts/ensure_leanrt_pic.sh"
        RESULT_VARIABLE PIC_RES
    )
    if(NOT PIC_RES EQUAL 0)
        message(FATAL_ERROR "Failed to build PIC Lean runtime archive: ${LEANRT_PIC_LIB}")
    endif()
endif()

set(LEANALIGN_LAKE_IR "${LEANALIGN_ROOT}/.lake/build/ir")
set(LEANALIGN_GENERATED_C
    "${LEANALIGN_LAKE_IR}/LeanAlign/Kernel/Basic.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Kernel/RLE.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Kernel/Affine.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Kernel/SemiGlobal.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Kernel.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Spec/Levenshtein.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Spec/Scoring.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Spec/Hamming.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Spec/Gotoh.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Spec/SemiGlobal.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Spec.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/RefDP/Levenshtein.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/RefDP/Gotoh.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/RefDP/SemiGlobal.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/RefDP/Banded.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/RefDP/WFA.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/RefDP.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Primitives/BitVecSimd.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/Primitives/Simd.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/Levenshtein.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/Traceback.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/Hamming.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/ScoringMatrix.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/Gotoh.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/GotohTraceback.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/Myers.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/GotohSimd.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/MyersBanded.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP/WFA.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/ExecDP.c"
    "${LEANALIGN_LAKE_IR}/LeanAlign/FFI/Exports.c"
)

foreach(GEN_SRC IN LISTS LEANALIGN_GENERATED_C)
    if(NOT EXISTS "${GEN_SRC}")
        message(FATAL_ERROR "Missing Lake-generated C source: ${GEN_SRC}. Run `lake build` first.")
    endif()
endforeach()

set(LEAN_LIB_DIR "${LEAN_SYSROOT}/lib/lean")
set(LEAN_EXT_LIB_DIR "${LEAN_SYSROOT}/lib")
set(VERSION_SCRIPT "${CMAKE_CURRENT_SOURCE_DIR}/leanalign.lds")

set(SANITIZER_COMPILE_FLAGS "")
set(SANITIZER_LINK_FLAGS "")
if(LEANALIGN_SANITIZE)
    set(SANITIZER_COMPILE_FLAGS -fsanitize=address,undefined -fno-omit-frame-pointer -g)
    set(SANITIZER_LINK_FLAGS -fsanitize=address,undefined)
    set(LEANALIGN_ENABLE_LTO OFF)
endif()

# ---------------------------------------------------------------------------
# 1. Standalone Shared Library (libleanalign.so)
#    Zero dependency on libleanshared.so; zero host RPATH / RUNPATH.
# ---------------------------------------------------------------------------
add_library(leanalign SHARED
    src/leanalign_shim.c
    src/leanalign_workspace.c
    src/leanalign_simd.c
    ${LEANALIGN_GENERATED_C}
)

# Link with C++ driver to resolve libleanrt_pic.a C++ standard library symbols cleanly
set_target_properties(leanalign PROPERTIES
    LINKER_LANGUAGE CXX
    VERSION 0.5.0
    SOVERSION 0
    SKIP_BUILD_RPATH TRUE
)

target_include_directories(leanalign
    PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
        $<INSTALL_INTERFACE:include>
    PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/src"
        "${LEAN_SYSROOT}/include"
)

target_compile_options(leanalign PRIVATE
    -O3
    -fPIC
    -fvisibility=hidden
    -ffunction-sections
    -fdata-sections
    -fwrapv
    ${SANITIZER_COMPILE_FLAGS}
)

if(LEANALIGN_ENABLE_LTO)
    include(CheckIPOSupported)
    check_ipo_supported(RESULT LTO_SUPPORTED OUTPUT LTO_MSG)
    if(LTO_SUPPORTED)
        set_property(TARGET leanalign PROPERTY INTERPROCEDURAL_OPTIMIZATION TRUE)
    endif()
endif()

target_link_options(leanalign PRIVATE
    "-Wl,--gc-sections"
    "-Wl,--version-script=${VERSION_SCRIPT}"
    "-static-libstdc++"
    "-static-libgcc"
    ${SANITIZER_LINK_FLAGS}
)

target_link_libraries(leanalign PRIVATE
    "-Wl,--start-group"
    "${LEAN_LIB_DIR}/libStd.a"
    "${LEAN_LIB_DIR}/libInit.a"
    "${LEAN_LIB_DIR}/libcadical.a"
    "${LEANRT_PIC_LIB}"
    "-Wl,--end-group"
    "${LEAN_EXT_LIB_DIR}/libuv.a"
    pthread
    dl
    m
)

# ---------------------------------------------------------------------------
# 2. Static Library Target (libleanalign_static.a)
# ---------------------------------------------------------------------------
add_library(leanalign_static STATIC
    src/leanalign_shim.c
    src/leanalign_workspace.c
    src/leanalign_simd.c
    ${LEANALIGN_GENERATED_C}
)

target_include_directories(leanalign_static
    PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
        $<INSTALL_INTERFACE:include>
    PRIVATE
        "${CMAKE_CURRENT_SOURCE_DIR}/src"
        "${LEAN_SYSROOT}/include"
)

target_compile_options(leanalign_static PRIVATE
    -O3
    -fPIC
    -ffunction-sections
    -fdata-sections
    -fwrapv
    ${SANITIZER_COMPILE_FLAGS}
)

target_link_libraries(leanalign_static INTERFACE
    "-Wl,--start-group"
    "${LEAN_LIB_DIR}/libStd.a"
    "${LEAN_LIB_DIR}/libInit.a"
    "${LEAN_LIB_DIR}/libcadical.a"
    "${LEANRT_PIC_LIB}"
    "-Wl,--end-group"
    "${LEAN_EXT_LIB_DIR}/libuv.a"
    stdc++
    pthread
    dl
    m
)

# ---------------------------------------------------------------------------
# 3. C & C++ Test Suite
# ---------------------------------------------------------------------------
if(LEANALIGN_BUILD_TESTS)
    enable_testing()

    add_executable(test_c_api tests/test_c_api.c)
    target_link_libraries(test_c_api PRIVATE leanalign)
    target_compile_options(test_c_api PRIVATE -Wall -Wextra -Werror ${SANITIZER_COMPILE_FLAGS})
    target_link_options(test_c_api PRIVATE ${SANITIZER_LINK_FLAGS})
    add_test(NAME c_api_smoke_and_leak COMMAND test_c_api)

    add_executable(test_cpp_mt tests/test_cpp_mt.cpp)
    target_link_libraries(test_cpp_mt PRIVATE leanalign pthread)
    target_compile_options(test_cpp_mt PRIVATE -Wall -Wextra -Werror ${SANITIZER_COMPILE_FLAGS})
    target_link_options(test_cpp_mt PRIVATE ${SANITIZER_LINK_FLAGS})
    add_test(NAME cpp_mt_and_thread_churn COMMAND test_cpp_mt)

    add_executable(test_c_static tests/test_c_api.c)
    target_link_libraries(test_c_static PRIVATE leanalign_static)
    target_link_options(test_c_static PRIVATE "-Wl,--gc-sections" ${SANITIZER_LINK_FLAGS})
    target_compile_options(test_c_static PRIVATE -Wall -Wextra -Werror ${SANITIZER_COMPILE_FLAGS})
    add_test(NAME c_static_standalone COMMAND test_c_static)

    add_executable(test_simd_equiv_fuzz tests/test_simd_equiv_fuzz.c)
    target_link_libraries(test_simd_equiv_fuzz PRIVATE leanalign pthread)
    target_compile_options(test_simd_equiv_fuzz PRIVATE -O3 -Wall -Wextra -Werror ${SANITIZER_COMPILE_FLAGS})
    target_link_options(test_simd_equiv_fuzz PRIVATE ${SANITIZER_LINK_FLAGS})
    add_test(NAME gate2_simd_primitive_equiv_100k COMMAND test_simd_equiv_fuzz)

    if(EXISTS "${LEANALIGN_ROOT}/benchmarks/bench_native.c")
        add_executable(bench_native "${LEANALIGN_ROOT}/benchmarks/bench_native.c")
        target_link_libraries(bench_native PRIVATE leanalign)
        target_compile_options(bench_native PRIVATE -O3 -Wall -Wextra -Werror ${SANITIZER_COMPILE_FLAGS})
        target_link_options(bench_native PRIVATE ${SANITIZER_LINK_FLAGS})
    endif()

    if(EXISTS "${LEANALIGN_ROOT}/benchmarks/bench_m4_long_reads.c")
        add_executable(bench_m4_long_reads "${LEANALIGN_ROOT}/benchmarks/bench_m4_long_reads.c")
        target_link_libraries(bench_m4_long_reads PRIVATE leanalign)
        target_compile_options(bench_m4_long_reads PRIVATE -O3 -Wall -Wextra -Werror ${SANITIZER_COMPILE_FLAGS})
        target_link_options(bench_m4_long_reads PRIVATE ${SANITIZER_LINK_FLAGS})
    endif()
endif()
