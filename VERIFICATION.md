# Verification record · 复验记录

## Low-spectrum supplement · 低谱深化

On 3 December 2026, `bash scripts/verify_spectrum.sh` replayed the saved rational certificates locally. This covered the 19 equality witnesses at 1/6, the saved phase trees through the sixth cutoff and the individual 5/28 example. The archived fifth and sixth census records each contain eight consecutive first-speed ranges. We checked their range coverage, the arithmetic of each stage, and the totals against the 71 and 116 distinct residual tuples respectively. These are records of earlier full computations. This publication check replayed the certificates and reconciled the records. [Scan records](paper/spectrum-scan-records.txt) · [Complete census commands and evidence](paper/spectrum.en.md)

2026 年 12 月 3 日在本地重放了 `bash scripts/verify_spectrum.sh`，逐项检验了 1/6 的 19 组取等见证、直至第六个谱值的相位窗口证书和单组 5/28 的例子。第五、第六阈值各有八段以首速度划分的既有完整扫描记录。本轮核对了分段的连续性、各筛选步骤的计数与总数，并对照了去重后的 71 组、116 组残余速度。完整扫描数据取自先前的运行，本次发布核验重放了证书并核对记录。[分段扫描记录](paper/spectrum-scan-records.txt) · [完整扫描命令与证据](paper/spectrum.zh-CN.md)

## Continuous verification · 持续验证

**Full CI rebuild passed on 2 December 2026.** GitHub Actions rebuilt the global classification from a fresh checkout of [`544a6a5`](https://github.com/Aoireumhal/shifted-five-runners/commit/544a6a5cac1652150634df6dbc270e0cf022f799) in 1 h 56 min 32 s. It compiled all 1,133 five-speed atlas modules and 90 lower-dimensional atlas modules, checked the coverage tables for all ten primes, audited six declarations, and completed the full `leanchecker --fresh` replay from `Shifted.KernelSharp`. [Full rebuild and log](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46933019899/job/143646947093) · [Standard-tuple check](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46933019899/job/143646947327)

**全域分类已于 2026 年 12 月 2 日通过全量 CI 冷启动重建。** GitHub Actions 从干净检出的提交 [`544a6a5`](https://github.com/Aoireumhal/shifted-five-runners/commit/544a6a5cac1652150634df6dbc270e0cf022f799) 开始，耗时 1 小时 56 分 32 秒。它编译了全部 1,133 个五速度图集模块和 90 个低维图集模块，核验了十个素数的覆盖表，审计了六项声明，并从 `Shifted.KernelSharp` 完成了全导入闭包的 `leanchecker --fresh` 内核重放。[全量重建日志](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46933019899/job/143646947093) · [标准速度组核验](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46933019899/job/143646947327)

The first hosted run stopped at `Shifted.Complete` because the build script had not compiled its `Shifted.Dilation` import. The successful run above includes the build-order fix. [First-run error](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46916506137/job/143585868497#step:4:4405) · [Build fix](https://github.com/Aoireumhal/shifted-five-runners/commit/544a6a5cac1652150634df6dbc270e0cf022f799)

第一次托管运行在编译 `Shifted.Complete` 时停止，原因是构建脚本漏编了它导入的 `Shifted.Dilation`。上方通过的运行已补上这项依赖。[首次失败的日志行](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46916506137/job/143585868497#step:4:4405) · [修复提交](https://github.com/Aoireumhal/shifted-five-runners/commit/544a6a5cac1652150634df6dbc270e0cf022f799)

[Lean verification](.github/workflows/lean.yml) rebuilds the standard-tuple proof on every push and pull request using Lean 4.36.0. It checks the all-phase lower bound at `15/94`, the matching upper-bound witness, and failure at `1/6`. Each declaration uses `propext`, `Classical.choice` and `Quot.sound`, with zero native decisions. The job also reproduces the published 217-node rational certificate byte for byte.

每次推送和拉取请求会使用 Lean 4.36.0 重编译标准速度组的证明，审计任意初相位的 `15/94` 下界、达到相同上界的反例相位，以及 `1/6` 间距的失败。三项声明各只使用上述三个 Lean 标准公理，原生判定数为零。工作流还会逐字节再生发布的 217 节点有理数证书。

```sh
lake exe cache get $(sed -nE 's/^public import (Mathlib\..*)$/\1/p' Shifted.lean Shifted/PhaseCover/Core.lean)
lake build +Shifted.CanonicalSharpKernel
lake env lean -DwarningAsError=true AuditCanonical.lean > canonical-axioms.log
python3 scripts/check_axioms.py canonical-axioms.log --canonical-only
lake env leanchecker -v Shifted.CanonicalSharpKernel
python3 -B scripts/rebuild_sharp_certificate.py
```

The integer and real classifications and the universal sharp lower bound depend on the complete finite atlas. To rebuild from source and run the full audit and import-closure kernel replay, run `./verify.sh` locally or select `full` when manually starting the Lean verification workflow. The hosted full job has a six-hour limit. The local script can continue beyond that limit.

整数分类、实数分类和全域锐下界依赖完整的有限图集。使用 `./verify.sh` 在本地重建并运行完整公理审计和导入闭包内核重放，也可以手动启动 Lean verification 工作流并选中 `full`。GitHub 托管的完整任务限时六小时，本地脚本可以继续运行。

## Release preparation · 发布包核对

- Checked all 1,872 Lean proof modules and 253 files read by `include_str` against the previously verified proof tree. The only changes in those proof modules are three vendor modification notices. Checked that all project-local imports and bundled assets resolve.
- With Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json), re-elaborated the release copies of `Shifted.Complete`, `Shifted.RealComplete` and `Shifted.SharpFive` against previously compiled dependencies. Regenerated the standard-tuple phase certificate byte for byte from its exact rational generator. It has 217 nodes, 109 leaves and depth 12.
- Started `./verify.sh --no-cache` in a fresh project directory using the pinned Mathlib dependency cache. The build recompiled the vendored Minkowski modules. After resuming from the same clean directory, it had independently compiled at least 720 of the 1,133 full five-speed atlas blocks when this release was prepared. At release preparation, this local run had not completed the full rebuild. The previous proof tree completed a separate `leanchecker --fresh --verbose Shifted.SharpFive` run with exit code 0 on 2026-12-01. That ordinary kernel replay took about two hours and used the previously elaborated native decisions.

逐项核对了 1,872 个 Lean 证明模块与 253 份嵌入证书。除三个第三方修改声明外，证明内容与先前验证的版本逐字节一致。使用现有编译依赖重新编译了整数、实数和锐界三个主模块，并逐字节再生标准速度组的相位证书。使用固定依赖的空项目构建已重编译 Minkowski 模块。在同一目录续跑后，截至发布时已重新编译 1,133 个五速度主表证书模块中的至少 720 个。当时这次本地运行尚未完成全部冷启动步骤。先前证明树的完整普通内核重放于 2026 年 12 月 1 日以退出码 0 完成，耗时约两小时。

## Kernel-checked standard tuple · 标准速度组的内核复验

[CanonicalSharpKernel.lean](Shifted/CanonicalSharpKernel.lean) expresses the 217 certificate nodes as Lean constructors and checks them with `decide +kernel`. All 217 rows were reconstructed from the Lean literals and matched to the original certificate. The stand-alone module compiled with Lean 4.36.0 against the pinned Mathlib dependencies and passed `leanchecker -v Shifted.CanonicalSharpKernel`. The existing theorem names and statements are retained.

[CanonicalSharpKernel.lean](Shifted/CanonicalSharpKernel.lean) 把原证书的 217 个节点写成 Lean 构造器，通过 `decide +kernel` 复验。从 Lean 源码还原出的 217 行均与原证书一致。独立模块使用 Lean 4.36.0 和固定的 Mathlib 依赖编译，并通过单模块内核重放。原声明的名称和命题保持原样。

After extracting the stand-alone module, the release sources of `Shifted.RealGap` and `Shifted.KernelSharp` were re-elaborated using previously compiled atlas dependencies. All six declarations in `Audit.lean` passed the axiom check.

拆出独立模块后，使用先前编译的图集依赖重编译了发布版的 `Shifted.RealGap` 和 `Shifted.KernelSharp`，`Audit.lean` 中的六项声明均通过公理审计。

## Axiom audit · 公理审计

The standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The kernel-checked standard tuple removes the single native decision `canonicalSharpChecked` from the universal result. The updated universal result has the same axiom set as the integer and real classifications.

| Lean declaration | Standard axioms | Native decisions |
| --- | ---: | ---: |
| `Shifted.five_unique_exception` | 3 | 1,523 |
| `Shifted.five_all_positive_real_speeds` | 3 | 1,523 |
| `Shifted.canonicalSharp` | 3 | 1 |
| `Shifted.canonicalSharpKernel` | 3 | 0 |
| `Shifted.five_sharp_universal_clearance` | 3 | 1,524 |
| `Shifted.five_sharp_universal_clearance_kernel_canonical` | 3 | 1,523 |

三项标准公理是 `propext`、`Classical.choice` 和 `Quot.sound`。标准速度组的新版证书消除了全域锐界对 `canonicalSharpChecked` 这一项原生判定的依赖。新版全域锐界与整数、实数分类使用同一组公理。

[verify.sh](verify.sh) builds the new module, runs [Audit.lean](Audit.lean), checks the counts and named axiom sets with [check_axioms.py](scripts/check_axioms.py), and then starts the full import-closure kernel replay from `Shifted.KernelSharp`.

[verify.sh](verify.sh) 编译新模块，运行 [Audit.lean](Audit.lean)，由 [check_axioms.py](scripts/check_axioms.py) 核查数量及公理集合，然后从 `Shifted.KernelSharp` 启动全导入闭包内核重放。
