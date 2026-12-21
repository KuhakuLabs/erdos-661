#!/bin/sh
# Compile each module from source against the Mathlib supplied by Nix.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:?Run inside nix develop}"

lean --version
for module in LabelScreen ClosingSequence ProjectedCount ProjectedBridge HeightBridge \
    SumTwoSquares 661
do
    echo "Checking $module"
    lean -o "$build/$module.olean" "$module.lean"
done
