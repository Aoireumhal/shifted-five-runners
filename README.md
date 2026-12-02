# The shifted lonely runner problem for five speeds

**AI contribution.** OpenAI’s Codex did most of the proof development, Lean formalization, verification scripting, and drafting in English and Chinese. The project initiator directed the research and requested follow-up investigations.

[Chinese proof (PDF)](paper/proof-v1.1.zh-CN.pdf)

[中文](README.zh-CN.md) · [Proof](paper/proof.en.md) · [中文证明](paper/proof.zh-CN.md) · [Verification record](VERIFICATION.md)

For five distinct positive speeds, every initial phase admits a time with all five runners at distance at least $`1/6`$ from the nearest integer, except when the sorted speeds are a positive multiple of $`(1,2,3,4,5)`$. Over all speeds and phases, the largest guaranteed distance is $`15/94`$.

Blanco, Criado and Santos previously proved the exact value and exhibited a worst phase for $`(1,2,3,4,5)`$ in Proposition 5.11. This project gives a computer-assisted proof of global uniqueness, independently checks the standard tuple in Lean, and proves the real-speed statement. [Original paper](https://doi.org/10.1007/s13163-026-00609-0)

## Verification

**Global classification CI status (2 December 2026).** When this note was posted, the global classification had yet to complete a fresh end-to-end CI rebuild. The first full job for commit `9d8a17e` is linked below. Its scope includes rebuilding the project’s atlas from source, auditing all six declarations, and replaying the full import closure. The standard-tuple job passed separately. [Full job and live log](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46916506137/job/143585868497) · [Standard-tuple result](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46916506137/job/143585868998)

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

## Publication and verification history

The manuscript is public on GitHub. This repository lists no arXiv identifier or independent peer-review report for this manuscript. The commits below document public revisions. The first public snapshot sets the limit of what Git history can establish about earlier work.

- [First public proof and bilingual manuscript](https://github.com/Aoireumhal/shifted-five-runners/commit/d60638364592f5bbf9dcecf62a4d39825f80af4b)
- [Check all 217 canonical certificate nodes with the ordinary Lean kernel](https://github.com/Aoireumhal/shifted-five-runners/commit/208705afa28451a34b6dc7f959c10dffd6f587dc)
- [Separate the standard-kernel proof from the native checks in the global classification](https://github.com/Aoireumhal/shifted-five-runners/commit/340c25877c8020c86ad6cc03813a3f9e2188650b)

[Full commit history](https://github.com/Aoireumhal/shifted-five-runners/commits/main/) · [License terms](LICENSE)

Project-authored software is available under Apache-2.0. Original manuscripts, figures, and documentation are available under CC BY 4.0.
