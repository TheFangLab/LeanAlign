#!/usr/bin/env bash
set -euo pipefail

export LEAN_SYSROOT="/home/fangli/projects/math/lean-4.37.0-rc2-linux"
export PATH="${LEAN_SYSROOT}/bin:${PATH}"

LEAN_VER="$("${LEAN_SYSROOT}/bin/lean" --version | head -n 1)"
if [[ "${LEAN_VER}" != *"4.37.0-rc2"* ]]; then
    echo "ERROR: Expected Lean 4.37.0-rc2, got: ${LEAN_VER}" >&2
    exit 1
fi
