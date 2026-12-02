# The shifted lonely runner problem for five speeds

[Chinese proof (PDF)](paper/proof-v1.1.zh-CN.pdf)

[中文](README.zh-CN.md) · [Proof](paper/proof.en.md) · [中文证明](paper/proof.zh-CN.md) · [Verification record](VERIFICATION.md)

For five distinct positive speeds, every initial phase admits a time with all five runners at distance at least $`1/6`$ from the nearest integer, except when the sorted speeds are a positive multiple of $`(1,2,3,4,5)`$. Over all speeds and phases, the largest guaranteed distance is $`15/94`$.

Blanco, Criado and Santos previously proved the exact value and exhibited a worst phase for $`(1,2,3,4,5)`$ in Proposition 5.11. This project gives a computer-assisted proof of global uniqueness, independently checks the standard tuple in Lean, and proves the real-speed statement. [Original paper](https://doi.org/10.1007/s13163-026-00609-0)

## Verification

To check the exceptional ray with Python 3, run the following command. It regenerates all 217 nodes of the exact rational phase certificate and compares them byte for byte with the published data.

```sh
python3 -B scripts/rebuild_sharp_certificate.py
```

For the global classification, install [Elan](https://github.com/leanprover/elan), Git, Python 3 and a C toolchain, then run:

```sh
./verify.sh
```

The first run fetches the pinned Mathlib dependencies and compilation cache. The script recomputes the finite checks, verifies the named assumption sets reported by [Audit.lean](Audit.lean), and replays the full Lean import closure. Allow several gigabytes of working space and several hours. Use `LEAN_NUM_THREADS=1 ./verify.sh` for lower parallelism or `./verify.sh --no-cache` to skip fetching the Mathlib compilation cache.

The integer classification, real classification and strongest universal sharp theorem share the same three standard Lean axioms and 1,523 proof-local `native_decide` assumptions. Those finite checks rely on Lean’s native evaluator and compiler. On the exceptional ray alone, `canonicalSharpKernel` checks all 217 nodes with the ordinary kernel and uses only the three standard axioms. [Kernel proof](Shifted/KernelSharp.lean) · [Audit for all six declarations](VERIFICATION.md)

## Sources

The build pins Lean 4.36.0 and Mathlib v4.36.0. Three adapted geometry-of-numbers modules by Ralf Stephan are provided under Apache 2.0. [Upstream and changes](Shifted/Vendor/Minkowski/SOURCE.md) · [License](Shifted/Vendor/Minkowski/LICENSE)

The proof development and exposition used AI assistance. The verification records describe machine checks. This repository is a public research manuscript.
