#!/bin/sh
set -eu
cd "$(dirname "$0")"

if ! command -v lake >/dev/null 2>&1; then
    echo "Install Elan and put lake on PATH. The lean-toolchain file pins Lean 4.36.0." >&2
    exit 1
fi

# Limit parallel compilation unless the caller chooses another thread count.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "${1:-}" in
    --no-cache) use_cache=false; shift ;;
    "") use_cache=true ;;
    *) echo "Usage: ./verify.sh [--no-cache]" >&2; exit 2 ;;
esac
if [ "$#" -ne 0 ]; then
    echo "Usage: ./verify.sh [--no-cache]" >&2
    exit 2
fi
if [ "$use_cache" = true ]; then
    # Direct Mathlib imports in the proof closure, one per line.
    xargs lake exe cache get < mathlib-modules.txt
fi

python3 scripts/warm_lean_branches.py Shifted.CertifiedHeight Shifted.FiniteConnection
python3 scripts/verify_native_atlas.py --jobs "$LEAN_NUM_THREADS"
python3 scripts/verify_native_atlas.py --minor --jobs "$LEAN_NUM_THREADS"
python3 scripts/verify_prime_tables.py
python3 scripts/verify_census_lean.py
lake build +Shifted.IrrationalSpeeds +Shifted.PhaseCover.Sharp

# Keep the checked finite census in place when elaborating these two modules.
build_lib=.lake/build/lib/lean/Shifted
lake env lean -DwarningAsError=true -o "$build_lib/RealComplete.olean" Shifted/RealComplete.lean
lake env lean -DwarningAsError=true -o "$build_lib/SharpFive.olean" Shifted/SharpFive.lean
lake env lean -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose Shifted.SharpFive
