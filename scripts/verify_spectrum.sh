#!/usr/bin/env bash
# Replay the spectrum supplement against the checkout's published base certificates.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 - "$root/paper/spectrum-replay.zip" "$work" <<'PY'
import sys
from zipfile import ZipFile

with ZipFile(sys.argv[1]) as archive:
    archive.extractall(sys.argv[2])
PY
export SHIFTED_PROJECT="$root"
bash "$work/spectrum/replay.sh" "$@"
