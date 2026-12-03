# The bottom of the shifted five-runner spectrum

[中文证明导读](spectrum.zh-CN.md) · [Topology paper (PDF)](shifted-spectrum-topology.pdf) · [Proofs, data and replay programs](spectrum-replay.zip)

For five distinct positive real speeds, minimize over all starting phases the best simultaneous distance from an integer over all forward times. Denote the result by $`\gamma(v)`$. Identifying speed tuples under permutation and common positive rescaling, the six smallest distinct values are as follows.

| Rank | Value | All attaining speed classes |
| ---: | ---: | --- |
| 1 | 15/94 | (1,2,3,4,5) |
| 2 | 1/6 | [19 primitive tuples, with rational phases](one-sixth-witnesses.tsv) |
| 3 | 14/83 | (1,3,4,5,7) |
| 4 | 35/202 | (1,3,4,7,8) |
| 5 | 15/86 | (2,3,5,7,15) |
| 6 | 3/17 | (1,2,3,4,14), (1,4,7,8,10), (3,4,7,8,10) |

Every remaining tuple has $`\gamma(v)\ge353/2000=3/17+1/34000`$. Blanco, Criado and Santos computed the standard value and tabulated low-height examples, including the fifth and sixth values and their extremizing phases. The classification above proves their ordering and exhausts the equality cases over all heights and all positive real speeds. The tuple (1,3,4,8,11) also has exact value 5/28; the position and multiplicity of that value in the full spectrum remain open. [Original paper, Proposition 5.11](https://arxiv.org/html/2603.24784v4#S5.SS3) · [Original computation table](https://github.com/criado/shifted_lonely_runner_conjecture_counterexample/blob/fd0dbc5f2c7450ae8d7b784e855019507d5a8efd/output/n5_s100.out)

## How the finite certificates imply a global result

A speed vector of rational rank at least two has value at least 1/5. A rank-one vector scales to primitive positive integers. For those integers, with $`H=\sum_i v_i`$, the geometric bound is $`\gamma(v)\ge 1/5-90/H`$. At $`H\ge3830`$ this exceeds 353/2000. The remaining census considers strictly increasing primitive tuples with $`H\le3829`$. [Lean orbit reduction](../Shifted/IrrationalSpeeds.lean) · [Proof of the base classification](proof.en.md)

For the last cutoff, the eight scan ranges partition 154,902,252 triples of initial coordinates. Modular tests leave 8,472,728 primitive candidates. Auxiliary integer directions reduce this to 9,903, and an additional grid test removes 9,787. The final list has 116 tuples. It contains the 26 exceptional classes in the table. For the other 90, rational phase-window trees prove the bound 353/2000. A leaf gives five safe time intervals whose intersection is nonempty, and each split covers both closed halfspaces, including their common boundary. Upper witnesses are checked over the whole period using all rational threshold crossings and a midpoint in each intervening interval. [Recorded fifth and sixth scans](spectrum-scan-records.txt)

A sharper grid step allows a target $`R>B/(2p)`$ for modulus $`p`$ and a bad block of width $`B`$. If $`k`$ speed residues vanish, the rounding argument chooses a real time offset before testing the grid. The union bound $`2kR+2(5-k)p(R-B/(2p))<1`$ guarantees an offset for which the zero-residue coordinates are safe and rounding each nonzero residue costs at most the allowed slack. The Chinese proof in the archive gives the interval endpoints, exact parameters and separate finite checks for each cutoff.

## Accumulation points

For fixed rational rank $`d`$, let $`S_d`$ be the set of distinct five-runner values. Its closure consists of all values of rank at least $`d`$. For the primitive integer spectrum $`S_1`$, the least points of its first four successive derived sets are 1/5, 1/4, 1/3 and 1/2; the fifth derived set is empty. This statement concerns distinct *values*. Repeating speed tuples with the same value does not create an accumulation point.

The proof passes from the forward orbit to its closed subtorus. The optimized distance is continuous under Hausdorff convergence; an integer character vanishing on a limiting subgroup eventually vanishes on all the approximating subgroups. The converse constructions produce strictly smaller, distinct values approaching the prescribed endpoints. For any fixed number $`N\ge2`$ of runners, the closed spectrum over all positive real speeds has ordinal order type $`\omega^{N-1}+1`$. [Proof of the topology results](shifted-spectrum-topology.pdf) · [LaTeX source](shifted-spectrum-topology.tex)

## Replaying the evidence

From the repository root run `bash scripts/verify_spectrum.sh` with Python 3.10 or later. The command extracts the source archive into a temporary directory and checks the saved rational witnesses and phase trees. The complete integer censuses are separate modes: `third`, `fourth`, `fifth` and `sixth`; these also need a C++20 compiler. For example, `bash scripts/verify_spectrum.sh sixth` rebuilds the modular tables and reruns all eight sixth-cutoff ranges in sequence.

The published base classification has its own full Lean CI replay. The supplement reuses its geometric reductions, supplies further Lean modules for height and the 1/6 case, and uses exact C++ and Python for the higher finite censuses. The topology result has a written proof. In the archive, `六分之一/lean/README.zh-CN.md` describes the optional generated Lean replay, `后续谱值/证明.md` gives the fifth and sixth proof, and `聚点层次/证明.md` gives the topology proof in Chinese. [Verification record](../VERIFICATION.md)
