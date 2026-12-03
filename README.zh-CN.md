# 五速度错位孤独跑者问题

**AI 参与说明。** 证明推导、Lean 形式化、核验脚本和中英文稿件主要由 OpenAI 的 Codex 完成。项目发起人确定研究方向并提出后续研究要求。

[中文证明 PDF](paper/proof-v1.1.zh-CN.pdf)

[English](README.md) · [中文证明](paper/proof.zh-CN.md) · [English proof](paper/proof.en.md) · [复验记录](VERIFICATION.md)

给定五个两两不同的正实速度，对任意初相位都能找到一个时刻，使五人到最近整数的距离同时至少为 $`1/6`$，唯一例外是排序后的速度为 $`(1,2,3,4,5)`$ 的正数倍。若对所有速度与初相位要求同一个保证值，则最优值为 $`15/94`$。

Blanco、Criado 和 Santos 已在命题 5.11 算出标准速度组的准确值，并给出达到该值的最坏相位。本项目提供全局唯一性的计算机辅助证明，在 Lean 中独立核验标准速度组，并证明正实速度的分类。[原论文](https://doi.org/10.1007/s13163-026-00609-0)

## 最小的六个谱值

五个不同正实速度在任意初相下能保证的共同安全距离，最小六个不同值依次是 **15/94、1/6、14/83、35/202、15/86、3/17**。按共同缩放与重排，共有 26 类速度取到这些值。其余速度组一律至少为 353/2000。谱的第一聚点为 1/5。[取等速度组与证明](paper/spectrum.zh-CN.md) · [谱的导集论文 PDF](paper/shifted-spectrum-topology.pdf)

运行 `bash scripts/verify_spectrum.sh` 可重放保存的有理数证书。完整有限扫描入口及导集定理的解析证明见[深化稿](paper/spectrum.zh-CN.md)。

## 复验

**1/6 门槛的基础全域分类已于 2026 年 12 月 2 日通过全量 Lean CI 冷启动重建。** GitHub Actions 从干净检出的提交 [`544a6a5`](https://github.com/Aoireumhal/shifted-five-runners/commit/544a6a5cac1652150634df6dbc270e0cf022f799) 开始，耗时 1 小时 56 分 32 秒。它编译了全部 1,133 个五速度图集模块和 90 个低维图集模块，核验了十个素数的覆盖表，审计了六项声明，并从 `Shifted.KernelSharp` 完成了全导入闭包的 `leanchecker --fresh` 内核重放。[全量重建日志](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46933019899/job/143646947093) · [标准速度组核验](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46933019899/job/143646947327)

要复核例外速度组的锐界，只需 Python 3。以下命令以有理数重新生成全部 217 个证书节点，并与发布数据逐字节比对。

```sh
python3 -B scripts/rebuild_sharp_certificate.py
```

要复核全域分类，请安装 [Elan](https://github.com/leanprover/elan)，准备 Git、Python 3 和 C 编译工具，然后运行：

```sh
./verify.sh
```

首次运行会取得固定版本的 Mathlib 依赖及编译缓存。脚本会重做有限验算，核对 [Audit.lean](Audit.lean) 列出的公理集合，并从普通内核重放全部导入模块。完整运行请预留数 GB 工作空间和数小时。`LEAN_NUM_THREADS=1 ./verify.sh` 可降低并行度。`./verify.sh --no-cache` 可跳过下载 Mathlib 编译缓存。

整数分类、实速度分类及最强的全域锐界定理依赖同一组公理：三项标准 Lean 公理，以及 1,523 项由 `native_decide` 生成的有限判定。这些判定依赖 Lean 的原生求值器与编译器。例外速度组的定理 `canonicalSharpKernel` 由普通内核检查全部 217 个节点，只依赖三项标准公理。[内核证明](Shifted/KernelSharp.lean) · [六条声明的公理审计](VERIFICATION.md)

## 来源

项目固定使用 Lean 4.36.0 和 Mathlib v4.36.0。Ralf Stephan 编写的三个数的几何模块在适配后以 Apache 2.0 许可随项目提供。[上游来源与修改说明](Shifted/Vendor/Minkowski/SOURCE.md) · [许可证](Shifted/Vendor/Minkowski/LICENSE)

## 发布与验证记录

本项目以 GitHub 研究稿发布。仓库未列出本稿的 arXiv 编号或独立同行评审报告。以下提交可用于追溯公开版本。首次公开前的逐步推导仅在有同期记录时才能还原。

- [首次公开证明与双语稿](https://github.com/Aoireumhal/shifted-five-runners/commit/d60638364592f5bbf9dcecf62a4d39825f80af4b)
- [用普通 Lean 内核核对标准组全部 217 个证书节点](https://github.com/Aoireumhal/shifted-five-runners/commit/208705afa28451a34b6dc7f959c10dffd6f587dc)
- [区分普通内核证明与全域分类的原生计算检查](https://github.com/Aoireumhal/shifted-five-runners/commit/340c25877c8020c86ad6cc03813a3f9e2188650b)

[完整提交历史](https://github.com/Aoireumhal/shifted-five-runners/commits/main/) · [代码与稿件许可](LICENSE)

项目原创代码依 Apache-2.0 许可，原创论文、图和说明依 CC BY 4.0 许可。
