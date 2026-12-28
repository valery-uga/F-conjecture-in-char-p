#!/bin/sh
# Run the pinned compiler against compiled dependencies, without contacting a remote.
set -eu
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
p=${MATHLIB_PACKAGES:-"$PWD/.lake/packages"}
if [ ! -d "$p/mathlib/.lake/build/lib/lean" ]; then
    echo "Set MATHLIB_PACKAGES to a .lake/packages directory with compiled dependencies." >&2
    exit 1
fi
export LEAN_PATH="${LEAN_PATH:-$PWD}"
for d in "$p"/*/.lake/build/lib/lean; do
    if [ -d "$d" ]; then LEAN_PATH="$LEAN_PATH:$d"; fi
done
exec lean -j1 -M 4700 -R . "$@"
