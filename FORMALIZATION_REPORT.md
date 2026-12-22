# Formalization report

This repository formalizes Igor Kortchemski and Cyril Marzouk, “Large deviation local limit theorems
and limits of biconditioned planar maps”, *Ann. Appl. Probab.* 33(5) (2023), 3755–3802,
doi:10.1214/22-AAP1906. The published version governs the numbering and the statements. In
arXiv:2101.01682v3, titled “Large deviation Local Limit Theorems and limits of biconditioned
Trees and Maps”, published Lemma 2.2 is Lemma 2.1, Theorem 2.4 is Theorem 2.2, and
Propositions A.1–A.5 are Propositions 6.1–6.5. Sections 1, 3, 4 and 5 are identical.
[Published version](https://doi.org/10.1214/22-AAP1906) · [arXiv version](https://arxiv.org/abs/2101.01682v3)

The MSC2020 primary codes are 60F05, 60F17 and 05C80. The secondary codes are 60D05 and
05C05. The arXiv category is math.PR. The export is based on development revision `e0c506a`
with merge `4f36873`.

## Conditional map theorems

**Theorems 1.2, 5.2 (i)–(iii), 5.4 (i)–(iii) and 5.5 all take
`MapInvariancePrinciple B` as an explicit hypothesis.** This is the one cited result
assumed in the formalization. It states the needed prescribed-face-degree results of
Marzouk, *Ann. H. Lebesgue* 5 (2022), Theorems 1.1–1.3, for bipartite maps with boundary.
Its three fields give relative compactness at the prescribed scale, convergence to the
Brownian sphere for negligible perimeter and maximum inner degree, and convergence to the
Brownian continuum random tree (CRT) for dominating perimeter. The Brownian sphere law
`B` is a parameter. Quadrangulations of boundary length four meet the sphere field's
premises, so uniqueness of the weak limit determines any such `B`. The CRT law is
constructed from the standard Brownian excursion. The finite computations in Examples
5.1 and 5.3 are proved without this hypothesis.
[Invariance principle](BiconditionedTreesMaps/Defs/MapsInvariance.lean#L28) · [Uniqueness argument](BiconditionedTreesMaps/Defs/MapsGeometry.lean#L385)

Finite weighted walk bridges are words with fixed length and sum, with mass proportional
to the product of the increment weights. Łukasiewicz words encode plane trees and record
a leaf at every increment of −1. The proof uses the separate nonnegative bridge and
binary placement mask of Lemma 4.2, followed by the rotation of Lemma 4.1.
The bridge and tree path statements use the Skorokhod $J_1$ topology. Rooted bipartite
maps are dart permutation systems modulo relabelling. The map laws use the entire
vertex space with graph distance and uniform vertex mass in the
Gromov–Hausdorff–Prokhorov (GHP) topology. The map proofs transfer the tree estimates
to prescribed degree profiles and then invoke the corresponding field of the hypothesis.

## Statement correspondence

Each of the 40 numbered statements, counting separately the formalized parts and
excluding remarks, is proved in the `BiconditionedTreesMaps` namespace. Every declaration
below is selected by exactly one of the seven configurations in the table's last column;
Theorems 1.1 (i)–(iii) and 1.2 are also selected by the main-results entry `main`. The module column gives the
suffix after `BiconditionedTreesMaps.Statements.` and links to the module source. The entry
column links to the corresponding configuration. The two examples are numbered statements
even though there are no limit hypotheses to discharge for their explicit computations.

| Published statement | Lean declaration | Module | Comparator entry |
| --- | --- | --- | --- |
| Theorem 1.1 (i) | [`theorem_1_1_i`](BiconditionedTreesMaps/Statements/Walks.lean#L22) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Theorem 1.1 (ii) | [`theorem_1_1_ii`](BiconditionedTreesMaps/Statements/Walks.lean#L34) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Theorem 1.1 (iii) | [`theorem_1_1_iii`](BiconditionedTreesMaps/Statements/Walks.lean#L43) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Theorem 1.2 | [`theorem_1_2`](BiconditionedTreesMaps/Statements/Maps.lean#L81) | [`Maps`](BiconditionedTreesMaps/Statements/Maps.lean) | [maps](maps/comparator.json) |
| Lemma 2.2 (i) | [`lemma_2_2_i`](BiconditionedTreesMaps/Statements/WalksII.lean#L18) | [`WalksII`](BiconditionedTreesMaps/Statements/WalksII.lean) | [walks-ii](walks-ii/comparator.json) |
| Lemma 2.2 (ii) | [`lemma_2_2_ii`](BiconditionedTreesMaps/Statements/WalksII.lean#L33) | [`WalksII`](BiconditionedTreesMaps/Statements/WalksII.lean) | [walks-ii](walks-ii/comparator.json) |
| Theorem 2.4 | [`theorem_2_4`](BiconditionedTreesMaps/Statements/Walks.lean#L53) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Lemma 3.1 (i) | [`lemma_3_1_i`](BiconditionedTreesMaps/Statements/Walks.lean#L65) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Lemma 3.1 (ii) | [`lemma_3_1_ii`](BiconditionedTreesMaps/Statements/Walks.lean#L73) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Theorem 3.2 (i) | [`theorem_3_2_i`](BiconditionedTreesMaps/Statements/WalksII.lean#L49) | [`WalksII`](BiconditionedTreesMaps/Statements/WalksII.lean) | [walks-ii](walks-ii/comparator.json) |
| Theorem 3.2 (ii) | [`theorem_3_2_ii`](BiconditionedTreesMaps/Statements/Walks.lean#L85) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [bridges](bridges/comparator.json) |
| Theorem 3.2 (iii) | [`theorem_3_2_iii`](BiconditionedTreesMaps/Statements/Walks.lean#L96) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [bridges](bridges/comparator.json) |
| Theorem 3.3 (i) | [`theorem_3_3_i`](BiconditionedTreesMaps/Statements/Walks.lean#L108) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [bridges](bridges/comparator.json) |
| Theorem 3.3 (ii) | [`theorem_3_3_ii`](BiconditionedTreesMaps/Statements/Walks.lean#L128) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [bridges](bridges/comparator.json) |
| Theorem 3.3 (iii) | [`theorem_3_3_iii`](BiconditionedTreesMaps/Statements/WalksII.lean#L107) | [`WalksII`](BiconditionedTreesMaps/Statements/WalksII.lean) | [walks-ii](walks-ii/comparator.json) |
| Proposition 3.4 | [`proposition_3_4`](BiconditionedTreesMaps/Statements/WalksII.lean#L63) | [`WalksII`](BiconditionedTreesMaps/Statements/WalksII.lean) | [walks-ii](walks-ii/comparator.json) |
| Proposition 3.5 | [`proposition_3_5`](BiconditionedTreesMaps/Statements/WalksII.lean#L76) | [`WalksII`](BiconditionedTreesMaps/Statements/WalksII.lean) | [walks-ii](walks-ii/comparator.json) |
| Proposition 3.6 | [`proposition_3_6`](BiconditionedTreesMaps/Statements/WalksII.lean#L90) | [`WalksII`](BiconditionedTreesMaps/Statements/WalksII.lean) | [walks-ii](walks-ii/comparator.json) |
| Lemma 4.1 | [`lemma_4_1`](BiconditionedTreesMaps/Statements/Trees.lean#L21) | [`Trees`](BiconditionedTreesMaps/Statements/Trees.lean) | [trees-ii](trees-ii/comparator.json) |
| Lemma 4.2 | [`lemma_4_2`](BiconditionedTreesMaps/Statements/Trees.lean#L31) | [`Trees`](BiconditionedTreesMaps/Statements/Trees.lean) | [bridges](bridges/comparator.json) |
| Theorem 4.3 (i) | [`theorem_4_3_i`](BiconditionedTreesMaps/Statements/TreesII.lean#L18) | [`TreesII`](BiconditionedTreesMaps/Statements/TreesII.lean) | [trees-ii](trees-ii/comparator.json) |
| Theorem 4.3 (ii) | [`theorem_4_3_ii`](BiconditionedTreesMaps/Statements/Trees.lean#L44) | [`Trees`](BiconditionedTreesMaps/Statements/Trees.lean) | [bridges](bridges/comparator.json) |
| Theorem 4.3 (iii) | [`theorem_4_3_iii`](BiconditionedTreesMaps/Statements/TreesII.lean#L35) | [`TreesII`](BiconditionedTreesMaps/Statements/TreesII.lean) | [bridges](bridges/comparator.json) |
| Theorem 4.4 (i) | [`theorem_4_4_i`](BiconditionedTreesMaps/Statements/TreesII.lean#L49) | [`TreesII`](BiconditionedTreesMaps/Statements/TreesII.lean) | [trees-ii](trees-ii/comparator.json) |
| Theorem 4.4 (ii) | [`theorem_4_4_ii`](BiconditionedTreesMaps/Statements/TreesII.lean#L70) | [`TreesII`](BiconditionedTreesMaps/Statements/TreesII.lean) | [trees-ii](trees-ii/comparator.json) |
| Theorem 4.4 (iii) | [`theorem_4_4_iii`](BiconditionedTreesMaps/Statements/TreesII.lean#L89) | [`TreesII`](BiconditionedTreesMaps/Statements/TreesII.lean) | [trees-ii](trees-ii/comparator.json) |
| Example 5.1 | [`example_5_1`](BiconditionedTreesMaps/Statements/Maps.lean#L16) | [`Maps`](BiconditionedTreesMaps/Statements/Maps.lean) | [maps](maps/comparator.json) |
| Theorem 5.2 (i) | [`theorem_5_2_i`](BiconditionedTreesMaps/Statements/Maps.lean#L36) | [`Maps`](BiconditionedTreesMaps/Statements/Maps.lean) | [maps](maps/comparator.json) |
| Theorem 5.2 (ii) | [`theorem_5_2_ii`](BiconditionedTreesMaps/Statements/Maps.lean#L52) | [`Maps`](BiconditionedTreesMaps/Statements/Maps.lean) | [maps](maps/comparator.json) |
| Theorem 5.2 (iii) | [`theorem_5_2_iii`](BiconditionedTreesMaps/Statements/Maps.lean#L66) | [`Maps`](BiconditionedTreesMaps/Statements/Maps.lean) | [maps](maps/comparator.json) |
| Example 5.3 | [`example_5_3`](BiconditionedTreesMaps/Statements/MapsII.lean#L21) | [`MapsII`](BiconditionedTreesMaps/Statements/MapsII.lean) | [stable-weights](stable-weights/comparator.json) |
| Theorem 5.4 (i) | [`theorem_5_4_i`](BiconditionedTreesMaps/Statements/MapsII.lean#L51) | [`MapsII`](BiconditionedTreesMaps/Statements/MapsII.lean) | [maps-ii](maps-ii/comparator.json) |
| Theorem 5.4 (ii) | [`theorem_5_4_ii`](BiconditionedTreesMaps/Statements/MapsII.lean#L68) | [`MapsII`](BiconditionedTreesMaps/Statements/MapsII.lean) | [maps-ii](maps-ii/comparator.json) |
| Theorem 5.4 (iii) | [`theorem_5_4_iii`](BiconditionedTreesMaps/Statements/MapsII.lean#L90) | [`MapsII`](BiconditionedTreesMaps/Statements/MapsII.lean) | [maps-ii](maps-ii/comparator.json) |
| Theorem 5.5 | [`theorem_5_5`](BiconditionedTreesMaps/Statements/MapsII.lean#L113) | [`MapsII`](BiconditionedTreesMaps/Statements/MapsII.lean) | [maps-ii](maps-ii/comparator.json) |
| Proposition A.1 | [`proposition_A_1`](BiconditionedTreesMaps/Statements/Walks.lean#L144) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Proposition A.2 | [`proposition_A_2`](BiconditionedTreesMaps/Statements/Walks.lean#L155) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Proposition A.3 | [`proposition_A_3`](BiconditionedTreesMaps/Statements/Walks.lean#L164) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Proposition A.4 | [`proposition_A_4`](BiconditionedTreesMaps/Statements/Walks.lean#L173) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |
| Proposition A.5 | [`proposition_A_5`](BiconditionedTreesMaps/Statements/Walks.lean#L187) | [`Walks`](BiconditionedTreesMaps/Statements/Walks.lean) | [walks](comparator.json) |

The near-zero Gaussian estimate of Lemma 2.2 (iii) enters the proof of Theorem 1.1
(iii) in the form of a Gaussian bound on the rescaled power of the characteristic
function. The two outer estimates have their own paper declarations in the table.
[Gaussian bound in the local-limit proof](BiconditionedTreesMaps/Proofs/LargeLLT.lean#L1118)

## Corrections to the paper

The following twelve items record corrections and substantive reading choices. In the
discussion, $Q_n$ is the sum of squared increments and $M_n$ is the maximum increment.
For tree and map boundary regimes, write $a=A(\rho)$, $d=1-a$, and
$\lambda_n=K_n-an$. Counterexamples here give mathematical evidence for the readings.
The table above links to the proved Lean forms. [Published paper and page references](https://doi.org/10.1214/22-AAP1906)

1. **Lemma 2.2 (ii), intermediate frequencies (pp. 3764–65).** The printed estimate
   combines a power decay with a coefficient smaller than $\eta^\alpha$. For
   $p(k)=2^{-k-1}$ and $x_n=n^2$, the modulus of the characteristic function at
   $s/\sigma_n$ tends to $(1+s^2)^{-1/2}$. At $\eta=1/2$ and $s=1$, the printed
   bound would be less than $1/2$, below the limit $1/\sqrt{2}$. The proof uses
   $1/s^2\le 1/\eta^2$ inside a negative power in the wrong direction.
   `lemma_2_2_ii` gives fixed $\eta',C>0$ and, for each $\eta>0$, a $q_\eta\in(0,1)$
   such that $|\phi_n(s/\sigma_n)|\le\min(q_\eta,C|s|^{-\alpha})$ eventually
   uniformly over $\eta\le |s|\le\eta'\sigma_n$. These are the contraction and
   power estimates used for Fourier inversion. The formalized part (i) uses
   the outer-frequency bound $C\sigma_n^{-\alpha}$ from the disk estimate.

2. **Theorem 3.2 (i), bulk square sum (p. 3772).** The printed limit of
   $Q_n/(n\sigma_b^2)$ is $m_b/\sigma_b^2$. For uniform step weights on $\{1,2,3\}$
   and $x_n=2n$, the printed value is 3, whereas Cauchy–Schwarz gives
   $Q_n/(n\sigma_b^2)\ge6$ for every bridge. `theorem_3_2_i` gives
   $1+m_b^2/\sigma_b^2$, the raw second moment divided by the variance. This is
   the value from Proposition A.1 (p. 3795) and the bulk tree calculation on p. 3784.

3. **Propositions 3.4 and 3.5, local-limit input (pp. 3774–76).** The printed
   premise uses $S^n$, already defined as the bridge. Its endpoint at time
   one is deterministic, so adjacent atoms vanish even near the point where
   the limiting density is positive. Both Lean statements use the unconditioned
   coefficients $[z^k]G(z)^{\lfloor nt\rfloor}$ with the tilt and normalization
   of (3.4), equivalently IID tilted atom probabilities. Proposition 3.4 uses
   the matched interior tilt and eventual interior mean range, with centering
   $x_nt$ and a density-defined bridge pinned at zero. Proposition 3.5 uses
   the boundary tilt, with centering $mnt$, normalized endpoint displacement
   tending to $c$, and the density-defined bridge to $c$ centered by $ct$.
   The tilt in the proof on p. 3776 specifies this boundary reading.

4. **Condensation tail (Theorems 3.3 (iii), 4.4 (iii), 5.4 (iii) and Proposition
   3.6).** The printed tail uses $w(k)\rho^{-k}$. Regular variation of that
   sequence forces $\rho=1$ by the radius formula. Lean uses the positive tilt
   $w(k)\rho^k$ (mobile offspring weights for maps) with index $-\beta$,
   $\beta>2$ and $\beta\ne3$. The law used in the proof on p. 3777 is the
   normalized positive tilt, which gives the intended range of radii.

5. **Finite-variance condensation threshold (pp. 3773, 3777, 3783, 3793).**
   The printed $\lambda_n\ge\sqrt{c\log n}$ with $c>(\beta-3)/\sigma^2$ is
   automatic once $\lambda_n/r_n\to+\infty$ in finite variance. In
   `proposition_3_6` and `theorem_3_3_iii` the hypothesis is eventually
   $\lambda_n\ge\sqrt{cn\log n}$ for some $c>(\beta-3)\sigma^2$. In the tree
   and map statements the threshold uses $N=n-K_n$, the exact excess
   $\lambda_n/d-1$, and $\operatorname{Var}(Z-1\mid Z>0)$ for the boundary
   offspring law of $Z$. Lemma 4.2 gives this row and excess. The walk scale
   agrees with the local estimate of Denisov–Dieker–Shneer (paper reference
   [23], Proposition 8.1 and Theorem 8.1) after returning from unit variance
   to the original units. The required condensation estimates are proved in Lean.

   For the recorded walk counterexample, take $p(k)$ proportional to $(k+1)^{-6}$ and
   $x_n=\lfloor mn+j(n)\sqrt n\rfloor$. For each fixed $j$, the lattice LLT gives
   $\Pr(S_n=x_n)\asymp n^{-1/2}$ and a uniform $O(n^{-1/2})$ bound on the
   $(n-1)$-step atoms. Hence for each fixed $\epsilon>0$ the conditional probability of
   a step larger than $\epsilon\sqrt n$ tends to zero by the tail bound and a union
   bound. Choose $j(n)\to\infty$ in sufficiently long successive blocks, starting
   each block late enough that the same estimate holds at $\epsilon=1/j(n)$.
   The printed threshold holds, but $M_n/\sqrt n\to_P0$ and $M_n^2/Q_n\to_P0$
   since $Q_n\ge x_n^2/n$. The rescaled path cannot have a unit jump. The sum of the
   centered residuals after deletion, divided by $\lambda_n$, tends to one,
   while the corresponding IID sum tends to zero. This also refutes the printed
   total-variation claim of Proposition 3.6. A tree version uses $\theta(0)=1/2$
   and $\theta(k+1)=u(k)/2$, where $u$ mixes that power law with a small atom at a
   large integer and the remaining mass at zero. The same diagonal argument on
   the separated walk gives $M_n/\sqrt n\to_P0$ with $Q_n\ge K_n\sim an$.
   Theorem 3.3 (iii) and Theorem 4.4 (iii) in Lean also record the asymptotic size
   of the maximum under the corrected hypotheses.

6. **Lemma 4.1, discrete Vervaat transform (p. 3780).** Rotating the cumulative
   coordinate pairs literally can fail. For $n=2$, $K=1$, constant weights, and
   increments $(-1,0)$, the first coordinates at indices 1 and 2 are $-1,-1$.
   Applying the printed Vervaat definition to those cumulative coordinates
   sums them again, giving $-1,-2$ and a minimum at the last index. The
   resulting rotation is the identity and the path violates the excursion
   prefix condition. `lemma_4_1` rotates the pairs
   $(\Delta W_i,\mathbf1_{\{\Delta W_i=-1\}})$ immediately after the first
   minimum of $W_1,\ldots,W_n$ and takes cumulative sums from $(0,0)$.
   In this example the resulting word is $(0,-1)$. This is the pushforward
   used in the cyclic-lemma proof.

7. **Tree compatibility, radius and norming (Sections 3.1 and 4).** The walk
   span-one convention of Section 3.1.1 does not impose span one on the
   positive offspring weights of Section 4.2. For instance, positive
   degrees $\{1,3\}$ give separated steps on $\{0,2\}$. The general Lean
   tree limits use `CompatibleLukaSizes`, which allows any sequence of
   compatible sizes, including a tail of an eventually compatible family.
   The proof transports endpoint $K-1$ to $(K-1-i(n-K))/h$ when the support is
   compressed from $i+h\mathbb N$. An earlier all-sizes reading of Theorem
   4.3 (iii) would force a unary weight through size two. It would exclude
   $\theta(0)=1$, $\theta(1)=0$, $\theta(k)=1$ for $k\ge2$. The small-leaf
   part 4.3 (ii) uses `CompatibleLukaRows` and the positive unary and binary
   weights of that regime. The map statements retain the explicit span-one
   condition of Section 5.1 where `MapSetup` is used.

   Lean makes the standing positive-radius convention explicit. If one
   drops it in 4.3 (ii), $\theta(0)=1$, $\theta(k+1)=\exp(k^3)$ and
   $K=\lfloor\sqrt n\rfloor$ give a radius-zero counterexample. Concentrating
   the separated endpoint on one coordinate dominates all split
   compositions, and the square sum divided by $2K$ diverges.
   `StableNorming` explicitly requires $r_n\to\infty$ because the
   equivalence $r_n^\alpha\sim nL(r_n)$ alone could probe values of $L$ near
   zero, where slow variation at infinity gives no control. At positive
   lengths the finite-variance norming is $\sqrt{n\sigma^2/2}$.

8. **Theorem 4.4 (i), excursion duration (pp. 3782, 3786–87).** The printed
   evaluation at $t/m$ invokes an excursion previously defined on $[0,1]$.
   For $m<1$ it goes beyond that interval. For $m>1$ it places the endpoint
   inside the excursion. At zero drift and stable index two, a Brownian
   excursion is positive in the interior, while $W_n/r_n\to0$. The proof
   pins the bridge at $1/m$. Lean takes its Vervaat excursion and traverses
   it in unit time, using $m^{-1/\alpha}$ times the unit-duration excursion
   with normalized endpoint $m^{1/\alpha}\lambda/d$. If $E$ denotes the
   resulting duration-adjusted law, the path limit is $\sqrt R\,E$, where
   $R=1+(m^2-m)/\sigma^2$ in finite variance and $R=1$ otherwise. The square
   limit is $2R/m$ for $\alpha=2$ and the squared-jump sum of $E$ otherwise.
   Theorem 4.4 (ii) uses the printed leaf-matched tilt and states existence
   of that tilt together with its path and square limits. Its squared excursion
   multiplier is $2\ell/(2\ell d-ma)$ in finite variance, with
   $2\ell=\mathbb E[Z(Z-1)]$, and $(\alpha-1)/d$ otherwise.

9. **Theorem 4.4 (iii), jump time and height (pp. 3783, 3788).** The printed
   limit $(1-t)\mathbf1_{\{t>0\}}$ is discontinuous from the right at zero,
   and the printed normalization by $\lambda_n$ gives height one.
   Lemma 4.2 and the proof on p. 3788 instead put the maximum at
   $\lambda_n/d$. Lean divides by $\lambda_n/d$ and uses the right-continuous
   limit $(1-t)\mathbf1_{\{t\ge0\}}$, on $[-1,1]$ translated to $[0,2]$.
   Thus the height at the printed scale is $1/d$. The intermediate
   subtraction $W_{nt}-K_nt$ on p. 3788 also gives the wrong endpoint for
   the already signed path $W$, whose endpoint is $-1$.

10. **Theorem 5.4 (iii), CRT distance scale (p. 3793).** The printed multiplier
    is $(2\lambda_n)^{-1/2}$. The dominating half-perimeter is asymptotic
    to $\lambda_n/d$ by the corrected tree result. Marzouk's Theorem 1.3
    uses the inverse square root of twice this half-perimeter. The Lean
    statement therefore uses $(2\lambda_n/d)^{-1/2}$ for convergence to
    the standard-excursion CRT. At the printed scale the distance in the
    limit is multiplied by $d^{-1/2}$. The proof controls the exceptional
    case in which deleting the dominant face leaves only digons.

11. **Example 5.3, normalization and endpoint (p. 3792).** The printed
    $L=1$ and $r_n=n^{1/\alpha}$ conflict with the coefficient $1/\alpha$
    in the printed normalized generating series. Lean sets $q_1=0$ and
    proves the stable boundary calculation for $1<\alpha<2$, with
    $L=1/\alpha$ and $r_n=(n/\alpha)^{1/\alpha}$. At $\alpha=2$, the extended
    weights give $q_2=1/12$ and zero weights for the other positive
    half-degrees. The generating polynomial $1+z^2/4$ has $F''(2)=1/2$,
    infinite radius and singleton positive support, which violates the
    span-one condition. The polynomial and derivative are stated separately.

12. **Theorem 5.5, meaning of nondegenerate (p. 3793).** The paper states
    tightness and calls the behavior nondegenerate. Its discussion on
    p. 3793 explicitly rules out convergence to a deterministic space.
    With finite normalized excess and $1<\alpha<2$, Lean gives tightness
    at scale $r_n^{-1/2}$ and excludes convergence of the sequence to the
    Dirac law at any deterministic compact measured space.

The disk hypotheses in `LargeEndpointPGF` and `MapBoundedAwayFromPole` test the
interior portion of each compact set in the punctured closed disk. This makes
the boundedness condition usable without boundary values of the power series.
Proposition A.5 allows either sign of the finite normalized displacement, as
in its own statement and the boundary-tilt calculation. In Theorem 5.2 (i),
existence of the matching interior tilt is a conclusion.

Several proof displays also need corrections without a change of the final
conclusion. In Section 2 the third and fourth raw-moment coefficients in
descending factorial order are $(1,3,1)$ and $(1,6,7,1)$. The ratio in (2.8)
tends to $\alpha+1$, and the variance in the small-endpoint proof of
Proposition A.2 is asymptotic to $x_n/n$. For the lattice LLT in (2.16) the
atoms are indexed by integers before subtracting $mn$. In Section 3 the
recentering on p. 3776 adds $\lambda t$ on the limiting side, and the
first maximizing index is divided by $n$ on p. 3778. In Section 4 the
finite-variance coefficient on p. 3786 uses variance $2\ell/(m\sigma^2)$,
and the signed path in the p. 3788 display uses $W_{nt}$ itself.

## Comparator entries

All eight Challenges import only Mathlib. The entry `main` gathers the two theorems of the
paper's introduction, Theorem 1.1 (i)–(iii) and Theorem 1.2, and is the entry for the
Palomar submission; the seven others together select all 40 statements. The Solutions supply the proved declarations
from the library and their dependencies. Each configuration selects the paper results
listed in the correspondence table and may also select auxiliary theorems and definitions
reached by those results. The table counts only the paper declarations.

| Entry | Challenge | Paper declarations | Definition holes |
| --- | --- | ---: | --- |
| [main](main/comparator.json) | [BiconditionedTreesMapsChallengeMain](BiconditionedTreesMapsChallengeMain.lean) | 4 | GHP pseudometric, connected-graph metric, coding pseudometric and Brownian bridge law |
| [walks](comparator.json) | [BiconditionedTreesMapsChallenge](BiconditionedTreesMapsChallenge.lean) | 11 | None |
| [bridges](bridges/comparator.json) | [BiconditionedTreesMapsChallengeBridges](BiconditionedTreesMapsChallengeBridges.lean) | 7 | Skorokhod metric and Brownian bridge law |
| [maps](maps/comparator.json) | [BiconditionedTreesMapsChallengeMaps](BiconditionedTreesMapsChallengeMaps.lean) | 5 | GHP pseudometric, connected-graph metric, coding pseudometric and Brownian bridge law |
| [walks-ii](walks-ii/comparator.json) | [BiconditionedTreesMapsChallengeWalksII](BiconditionedTreesMapsChallengeWalksII.lean) | 7 | Skorokhod metric and Brownian bridge law |
| [trees-ii](trees-ii/comparator.json) | [BiconditionedTreesMapsChallengeTreesII](BiconditionedTreesMapsChallengeTreesII.lean) | 5 | Skorokhod metric and Brownian bridge law |
| [maps-ii](maps-ii/comparator.json) | [BiconditionedTreesMapsChallengeMapsII](BiconditionedTreesMapsChallengeMapsII.lean) | 4 | GHP pseudometric, connected-graph metric, coding pseudometric and Brownian bridge law |
| [stable-weights](stable-weights/comparator.json) | [BiconditionedTreesMapsChallengeStableWeights](BiconditionedTreesMapsChallengeStableWeights.lean) | 1 | None |

- In **bridges**, **walks-ii** and **trees-ii**, `BGW.Skorokhod.dist_eq_j1Dist`
  determines the Skorokhod metric by its distance and metric extensionality.
  `BGW.ContinuumTrees.BrownianBridge.law_eq_iff` determines the Brownian bridge
  law by the means and covariances of its finite-dimensional Gaussian marginals.
  Evaluation cylinders generate the continuous-path Borel σ-algebra.
- In **main**, **maps** and **maps-ii**, `BGW.MetricMeasure.MeasuredGHSpace.dist_toMeasuredGHSpace`
  fixes the GHP pseudometric by the common-embedding infimum on representatives.
  `SimpleGraph.Connected.metricSpace_dist` fixes the metric for each connectedness
  witness by shortest-path distance. `BGW.ContinuumTrees.Coding.dist_point`
  fixes the coding pseudometric by the path values and the interval minimum.
  Extensionality pins each entire metric or pseudometric structure.
  `BGW.ContinuumTrees.BrownianBridge.maps_law_eq_iff` fixes the Brownian bridge
  law by the same Gaussian characterization.
- The documented `run_cmd` calls use Lean definition-height overrides to
  match the elaborated dependencies. **Bridges**, **walks-ii** and **trees-ii**
  set height 53 for the Brownian bridge law so that dependent bridge or
  excursion definitions retain the development's heights. **Main**, **maps** and
  **maps-ii** use that override for the excursion and CRT law, set height 34
  for the GHP pseudometric so the Borel instance uses the original height,
  and set height zero for the rooted-map isomorphism relation and `faceDegree`
  to match the imported bodies' visibility for the setoid and face statistics.
  **Walks** and **stable-weights** have no height overrides.

## Verification

**22 December 2026, source commit `c91fcbe`: GitHub Actions CI passed ([run](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/50932573867)), and the official Palomar full mechanical preflight (pipeline `d066dab`) passed for all seven entries, with the Lean kernel, con-ron and NanoDa accepting: [walks](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/50932620311), [bridges](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/50932625619), [maps](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/50932631202), [walks-ii](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/50932637218), [trees-ii](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/50932643189), [maps-ii](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/50932649207), [stable-weights](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/50932654705). The main-results entry `main` was added in commit `1e92209`, on which CI passed ([run](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51025618691)) and the official Palomar full mechanical preflight of `main` passed ([run](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51025645933)), with the Lean kernel, con-ron and NanoDa accepting. Later commits change documentation only. These preflights are the submitter's, distinct from Palomar's own verification of a submitted commit.**

| Check | Evidence |
| --- | --- |
| Statement freeze records | Checked for all 40 declarations in December 2026. |
| Local statement comparison and permitted axioms | All eight entries passed in December 2026, in the development repository. |
| Local kernel replay | All eight Solutions passed leanchecker and NanoDa replay in the same development verification. |
| Strict library and Solution build | The development library passed `lake build --wfail`. On 22 December 2026 the library and the first seven Solution targets passed a strict build with the export's local cache. |
| Challenge elaboration | The first seven exported Challenge targets built locally on 22 December 2026. The holes in these modules are intentional. |
| Direct axiom check | The CI step's command was run locally on the export on 22 December 2026. All 40 declarations reported exactly the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. |
| Static source inspection | All selected names have a declaration line in their Challenge according to the static anchor check. All Lean files have module headers. Each Challenge is within 1,000 lines and 100 KiB. |

The local comparison and replay use the development evidence listed above. From a public
checkout, use the Lake Comparator command in the README or the official Palomar workflow.
[Verification commands](README.md#verify)

The CI job elaborates each Challenge
and checks the theorem axioms with `#print axioms` in a temporary Lean file.
The Palomar workflow runs the full mechanical verifier for one entry per dispatch,
with a pin shared by the workflow reference and pipeline input.
[CI build and axiom check](.github/workflows/lean_action_ci.yml) · [Palomar workflow](.github/workflows/palomar.yml)

## Formalization process

Igor Kortchemski, a coauthor of the paper, directed the work and is the responsible
maintainer. GPT-6.2 Sol (OpenAI), Kimi K3.1 (Moonshot AI) and DeepSeek worked on Lean code
using Lean v4.35.0 and Mathlib. Claude coordinated the work and carried out audits.
Sonnet re-audited every main proof before sealing. Agents of several model families
drafted and audited the statements, with blind read-backs.

The provisional review covered 25 statements before proof work, with GPT-6.3 Astra
and Gemini reviewing independently. The intended increment-rotation reading of
Lemma 4.1 was settled after an objection to the literal reading. On 21 December 2026,
under delegation of the author's approval to an agent reviewer, Astra ratified 24
and rejected the then-current Theorem 4.3 (iii) because its all-sizes requirement
excluded legitimate compatible sequences. This review count includes the
`MapInvariancePrinciple` interface.

Astra, acting under the same delegation, approved the following 17 later statements
before their proof work on 21 December 2026. Lemma 2.2 (i)–(ii), Theorem 3.2 (i),
Propositions 3.4–3.6, Theorem 3.3 (iii), Theorem 4.3 (i) and the restated (iii),
Theorem 4.4 (i)–(iii), Example 5.3, Theorem 5.4 (i)–(iii), and Theorem 5.5.
No human review of the proofs is claimed.

The project uses the `bgw` Lake dependency
[random-trees-lean v1.1.2](https://github.com/igor-kortchemski/random-trees-lean/tree/2c870a62a4ce3c51a451342f7d4431b7d3a559c1),
at commit `2c870a62a4ce3c51a451342f7d4431b7d3a559c1`. That version was released for
this project and includes nineteen public computation lemmas for maps. The
[Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) specify
the build inputs.
