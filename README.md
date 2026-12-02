# The shifted lonely runner problem for five speeds

[Chinese proof (PDF)](paper/proof.zh-CN.pdf)

[中文](README.zh-CN.md) · [Proof](paper/proof.en.md) · [中文证明](paper/proof.zh-CN.md) · [Verification record](VERIFICATION.md)

For five distinct positive speeds, every initial phase admits a time with all five runners at distance at least $1/6$ from the nearest integer, except when the sorted speeds are a positive multiple of $(1,2,3,4,5)$. Over all speeds and phases, the largest guaranteed distance is $15/94$.

Blanco, Criado and Santos previously proved the exact value and exhibited a worst phase for $(1,2,3,4,5)$ in Proposition 5.11. This project gives a computer-assisted proof of global uniqueness, independently checks the standard tuple in Lean, and proves the real-speed statement. [Original paper](https://doi.org/10.1007/s13163-026-00609-0)

## Verification

With [Elan](https://github.com/leanprover/elan), Python 3, Git and a C toolchain available, run:

```sh
./verify.sh
```

The first run fetches the pinned Mathlib packages and compiled Mathlib cache. The script then recomputes the finite checks, prints the theorem assumptions from [Audit.lean](Audit.lean), and replays the ordinary kernel proofs for the full import closure. Allow several gigabytes of working space and several hours for a full run. `LEAN_NUM_THREADS=1 ./verify.sh` lowers parallelism. Use `--no-cache` to skip the Mathlib cache download and build dependencies locally. To regenerate the standard tuple's polyhedral certificate independently, run `python3 scripts/rebuild_sharp_certificate.py`.

The integer and real classification theorems each depend on three standard Lean axioms and 1,523 proof-local `native_decide` assumptions. The sharp theorem adds one such assumption. These checks rely on Lean’s native evaluator and compiler. The computer-assisted proof is available for independent review.

## Sources

The build pins Lean 4.36.0 and Mathlib v4.36.0. Three adapted geometry-of-numbers modules by Ralf Stephan are provided under Apache 2.0. [Upstream and changes](Shifted/Vendor/Minkowski/SOURCE.md) · [License](Shifted/Vendor/Minkowski/LICENSE)

The proof development and exposition used AI assistance. The verification records describe machine checks. This repository is a public research manuscript.
