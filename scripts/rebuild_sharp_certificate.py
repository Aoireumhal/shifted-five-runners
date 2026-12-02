"""Regenerate the standard five-runner certificate and compare it byte for byte."""

from pathlib import Path

from pack_cover import encode
from poly_cover import cover

speeds = (1, 2, 3, 4, 5)
root = Path(__file__).resolve().parents[1]
certificate = root / 'Shifted' / 'PhaseCover' / 'canonical-sharp.data'
regenerated = encode(speeds, cover(speeds, 15, 94), 15, 94).encode('ascii')
if regenerated != certificate.read_bytes():
    raise SystemExit('Regenerated sharp certificate differs from the supplied certificate.')
print('Regenerated sharp certificate matches.')
