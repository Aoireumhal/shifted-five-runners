# Global uniqueness of the shifted five-speed exception

[中文](proof.zh-CN.md) · [Verification](../README.md#verification)

For an ordered list of five speeds $v$ and arbitrary phases $s$, write $D_v(s,t)=\min_i\operatorname{dist}(s_i+v_i t,\mathbb Z)$. The distance is to the nearest integer. For every $0<v_1<\cdots<v_5$ in $\mathbb R$, the following hold.

1. A phase $s$ with $D_v(s,t)<1/6$ for all $t\in\mathbb R$ exists precisely when $v=d(1,2,3,4,5)$ for some $d>0$.
2. For every choice of $v$ and $s$, there is a time with $D_v(s,t)\ge15/94$. The constant is the largest possible.

The proofs use exact finite computations, with the Lean sources and checked certificates linked below.

## 1. Bound the height of an integer exception

Divide the integer speeds by their common divisor, absorbing the divisor into time. Put $H=\sum_i v_i$. Quotient $\mathbb R^5$ by the speed line $\mathbb R v$ and use the projected integer lattice. The image of $[-1,1]^5$ is a four-dimensional zonotope. The five absolute determinants of its four-generator parts are $v_i$ when measured in lattice units. Its volume is consequently $16H$. For the successive minima $\lambda_1\le\cdots\le\lambda_4$ of this body, Minkowski’s second theorem gives $\prod_j\lambda_j\le1/H$.

Lift independent lattice points realizing the successive minima to integer directions upstairs. For each lift we may subtract a real multiple of $v$ and bound its remaining coordinate errors by its minimum. The orbit with the first $k$ auxiliary directions satisfies a uniform distance bound $1/(6-k)$ for $k=1,2,3,4$. The argument uses the four-runner theorem, the lonely vector property for five rational planar vectors, and the rank-three parity classification. For $k=4$ the orbit covers all five coordinates. Centering the coefficients of the auxiliary directions in intervals of length one reduces the orbit back to the speed line with coordinate errors at most $\tfrac12\sum_{j=1}^k\lambda_j$. The distance to the nearest integer is 1-Lipschitz.

A failing phase at distance $1/6$ therefore forces the four partial sums of the minima to exceed $1/15$, $1/6$, $1/3$, and $2/3$. These are the partial sums of $a=(1/15,1/10,1/6,1/3)$. Concavity of the logarithm gives $\sum_i(\log\lambda_i-\log a_i)\ge\sum_i(\lambda_i-a_i)/\lambda_i$. Summing by parts, the right side is positive because the reciprocals of the minima are nonincreasing and the last partial sum is strictly positive. Thus the product exceeds $1/2700$, and $H\le2699$. [Height theorem](../Shifted/CertifiedHeight.lean) · [Quotient volume](../Shifted/QuotientVolume.lean) · [Rank-three proof](../Shifted/TwoAuxiliary.lean) · [Four-runner theorem](../Shifted/Four/Main.lean)

## 2. Scan the finite height range

For an integer modulus $p>0$, set $b_i=\lfloor p s_i+p/6\rfloor$. If a grid point $k$ has every residue $r_i=(v_i k+b_i)\bmod p$ satisfying $3r_i\ge p$, then $t=k/p$ works. Indeed, modulo one the actual position equals $r_i/p-1/6+\theta_i/p$ with $0\le\theta_i<1$. This lies in $[1/6,5/6)$. To show this sufficient condition for every phase, scan discrete phases for a point outside the union of the forbidden sets. Signed permutation and common-unit multiplication preserve the grid problem. A zero speed residue allows the corresponding coordinates to be placed at safe phases before taking grid steps. Equal absolute residues allow synchronization of a pair by choosing the grid origin, which reduces the number of active coordinates. [Reduction and symmetries](../Shifted/Coverage.lean) · [Modular soundness](../Shifted/Residues.lean)

The complete bounded scan uses the ten moduli $47,53,59,61,67,71,73,79,83,89$. Its proof checks the table of modular classes for each modulus and checks that every increasing tuple in the height range either has a verified modular certificate or occurs in the registry after normalization. The registry covers 373 low-height primitive cases and 47,360 high-height cases. Exact rational certificates for an auxiliary integer direction handle 209 of the low cases and 47,350 of the high cases. A certificate finds a direction close to a scalar multiple of the speed vector with coordinate errors at most $1/15$. The two-dimensional orbit admits distance $1/5$ by compression to four runners, and centering the direction coefficient costs at most $1/30$. Closed phase polyhedra handle 163 further low cases, and ten explicit analytic certificates finish the high cases. The sole outstanding case is $(1,2,3,4,5)$. This scan also verifies the low-height range independently of the published computation. [Finite scan](../Shifted/CompleteCensus.lean) · [Registry](../Shifted/Registry.lean) · [Analytic certificates](../Shifted/TenData.lean) · [Integer theorem](../Shifted/Complete.lean)

## 3. Extend to real speeds

Commensurable speeds are reduced to integers by rescaling time. For incommensurable speeds, normalize $v_1=1$. The simultaneous approximation lemma gives a positive integer $q$ and an integer vector $w$ with $w_1=q$ and each $|qv_i-w_i|$ arbitrarily small. With sufficiently small error, $w$ remains positive and strictly increasing. For every fixed height bound, the finitely many primitive integer directions below it have positive separation from $v$. Hence the primitive direction of $w$ can be forced to have height at least $20^4$.

At this height $\lambda_1\le1/20$. The two-dimensional orbit again achieves $1/5$. Returning to the original integer orbit costs at most $1/40$, yielding $7/40$. Since $w$ is integral, arrange that its good time $t$ belongs to $[0,1]$. At time $qt$ the real orbit differs by at most $\max_i|qv_i-w_i|$. Choosing this less than $1/120$ gives distance at least $1/6$. [Approximation proof](../Shifted/IrrationalSpeeds.lean) · [Uniform margin](../Shifted/RealGap.lean) · [Real theorem](../Shifted/RealComplete.lean)

## 4. The sharp constant

For $(1,2,3,4,5)$, the phase $(0,46,38,47,72)/94$ imposes an upper bound of $15/94$ for all times, and equality occurs at $t=39/94$. Proposition 5.11 of Blanco, Criado and Santos established both this extremal value for the standard tuple and its phase witness. It also reported the small-height scan and suggested global uniqueness. [Proposition 5.11](https://arxiv.org/html/2603.24784v4#S5.SS3) · [Published article](https://doi.org/10.1007/s13163-026-00609-0)

The independent Lean lower-bound certificate first translates time to fix the first phase at zero. The remaining four phases range in the unit cube. It splits that cube into 109 closed leaf regions. Each leaf supplies integers selecting a safe strip for each runner. The selected strips give five intervals for the common time. The verified nonnegative linear combinations certify that every lower endpoint is at most every upper endpoint throughout the leaf, so the five intervals share a time. The certificate gives $15/94$ for the standard tuple and, by rescaling, all its positive multiples. By the uniqueness theorem, all other tuples give at least $1/6$. [Sharp theorem](../Shifted/SharpFive.lean) · [Certificate](../Shifted/PhaseCover/canonical-sharp.data) · [Checker](../Shifted/PhaseCover/Sharp.lean)

The height argument follows the line of the zonotope and lonely vector reductions of Romanos Diogenes Malikiosis, Francisco Santos and Matthias Schymura. The exact finite classification and the proof-specific height bound are included in the Lean formalization. [Earlier geometric reductions](https://arxiv.org/abs/2411.06903)
