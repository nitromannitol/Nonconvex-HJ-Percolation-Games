# Nonconvex Hamilton–Jacobi homogenization under finite-range dependence, and convergence and oscillation in percolation games

[![CI](https://github.com/nitromannitol/Nonconvex-HJ-Percolation-Games/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Nonconvex-HJ-Percolation-Games/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Nonconvex-HJ-Percolation-Games/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Nonconvex-HJ-Percolation-Games/actions/workflows/comparator.yml)

A Lean 4 formalization of the papers

> **HJ.** [*Homogenization of nonconvex Hamilton–Jacobi equations under finite-range dependence*](paper/finite-range.pdf).
> AI-generated manuscript, unpublished.
>
> **Games.** [*Convergence and oscillation in percolation games*](paper/percolation-games.pdf).
> AI-generated manuscript, unpublished.

The first paper proves almost sure homogenization of Hamilton–Jacobi equations whose random Hamiltonian is uniformly coercive, not necessarily convex, and has a finite range of dependence, in every dimension at least two.
The second paper proves that the value per turn of a zero-sum lattice game with finitely dependent random payoffs converges under several conditions, and gives a game with independent payoffs where it oscillates.
Every numbered result of both papers is proved in Lean, with no `sorry` and only the standard axioms.
Twelve theorems from the literature, six for each paper, are not proved here; the Lean theorems that use them take them as explicit hypotheses (see [What is assumed](#what-is-assumed)).

## The papers

### Hamilton–Jacobi equations in a random medium

Let $H(p,x)=H(p,x,\omega)$ be a random continuous function of the momentum $p\in\mathbb R^d$ and the position $x\in\mathbb R^d$.
For $\varepsilon>0$ and a uniformly continuous initial datum $g$, let $u^\varepsilon$ be the viscosity solution of

$$u^\varepsilon_t+H(Du^\varepsilon,x/\varepsilon)=0\quad\text{in }\mathbb R^d\times(0,\infty),\qquad u^\varepsilon(\cdot,0)=g,$$

that is uniformly continuous on every strip $\mathbb R^d\times[0,T]$.
*Homogenization* means that, as $\varepsilon\to0$, $u^\varepsilon$ converges to the solution of a deterministic equation $u_t+\bar H(Du)=0$ with the same initial datum.
The hypotheses are:

- (H1) on each momentum ball, $H$ is Lipschitz in $p$ and uniformly continuous in $x$, with deterministic constants;
- (H2) uniform coercivity: $\inf_{x,\omega}H(p,x,\omega)\to\infty$ as $|p|\to\infty$;
- (H3) stationarity: the law of $H$ is invariant under spatial translations;
- (H4) finite range of dependence: the restrictions of $H$ to two Borel sets at distance greater than a fixed $\rho$ are independent.

No convexity in $p$ is assumed.
In the plane, Ziliotto (2017) constructed coercive stationary ergodic Hamiltonians for which homogenization fails.

**Theorem 1.1.** Let $d\ge2$ and assume (H1)–(H4).
There are a deterministic, locally Lipschitz, coercive function $\bar H$ and an event of probability one with the following property.
On this event, for every uniformly continuous $g$, the solutions $u^\varepsilon$ converge locally uniformly on $\mathbb R^d\times[0,\infty)$ to the solution of $u_t+\bar H(Du)=0$, $u(\cdot,0)=g$.

Let $S_t$ be the solution operator at $\varepsilon=1$ and $\ell_p(x)=p\cdot x$.
The decrease per unit time of a plane is $b_t(x,p)=(\ell_p(x)-S_t\ell_p(x))/t$.
The proof compares two thresholds for $b_t(0,p)$.
Fix an integer $\ell\ge1$.
The upper threshold $U(p)$ is the infimum of the levels $a$ such that, for every $A>0$, $\mathbb P(b_t(0,p)>a)\le\exp(-A(\log t)^\ell)$ for all large $t$.
The lower threshold $V(p)$ is the supremum of the levels $a$ with the same bound on $\mathbb P(b_t(0,p)<a)$.
The proof shows that $V=U$, and $\bar H$ is their common value.

**Theorem 1.2.** For every $d\ge1$ there is a smooth random Hamiltonian with values in $[0,1]$ that satisfies (H1), (H3) and (H4), but not (H2), such that almost surely $\liminf_{t\to\infty}b_t(0,0)=0$ and $\limsup_{t\to\infty}b_t(0,0)=1$.

For zero initial data $u^\varepsilon(0,1)=-b_{1/\varepsilon}(0,0)$, so the solutions do not converge at $(0,1)$.

### Percolation games

A token moves on $\mathbb Z^d$.
On each turn Max chooses an action $i\in I$ and Min an action $j\in J$, from finite sets.
Min pays Max $g(x,i,j)$, where $x$ is the current site, and the token moves to $x+q(i,j)$ for a fixed displacement array $q$.
The payoff vectors $(g(x,i,j))_{i,j}$ form a bounded stationary random field with a finite range of dependence, and both players see the whole field.
One of three rules decides who announces first: always Max, always Min, or a public fair coin on each turn.
The second player sees the first player's choice.
For a tilt $p$ the reward on a turn is $g(x,i,j)-p\cdot q(i,j)$.
Let $b_n(x,p)$ be the value of the total reward over $n$ turns from $x$, divided by $n$.
Let $d_\lambda(x,p)$ be the value when turn $k+1$ has weight $\lambda(1-\lambda)^k$.
Let $L$ be the lattice generated by the displacements and $E$ its real span.

**Theorem 1.1.** Fix a rule and suppose that $L$ has positive rank. Suppose that one of the following holds:

1. one player can force a visit from $x$ to every $y\in x+L$ in expected time at most $A|x-y|$;
2. $I=J=\{-1,1\}$ and $q(i,j)=iu+jv$ for linearly independent $u,v\in\mathbb Z^d$;
3. the game is *oriented*: some $u$ satisfies $u\cdot q(i,j)>0$ for all actions;
4. one of $I,J$ has a single element.

Then there is a deterministic $h\colon E\to\mathbb R$ such that, almost surely, $b_n(x,p)\to h(p)$ as $n\to\infty$ and $d_\lambda(x,p)\to h(p)$ as $\lambda\downarrow0$, for every $x$ and $p$.
The convergence is uniform for $|x|\le A_0n$ (respectively $A_0/\lambda$) and $|p|\le P$.
The deviation probabilities are at most $\exp(-A(\log n)^\ell)$ for every $A$ and $\ell$ in cases 1 and 2, and decay exponentially in cases 3 and 4.

**Theorem 1.2.** For every $d\ge2$ there is a game on $\mathbb Z^d$ with i.i.d. payoff vectors in $[0,1]^{I\times J}$, whose displacements include every signed coordinate step, with the following property.
Almost surely, for every start and each of the three rules, both the average and the discounted values have lower limit $1/2$ and upper limit $1$.
In dimension two Max has four actions and Min has eight.

**Corollary 1.3.** In the planar Bernoulli game, Max chooses a vertical unit step, Min a horizontal unit step, and Min pays one at each site that is open, independently with probability $\theta$.
For each rule both normalized values converge to a deterministic limit, on one event of probability one for all densities, tilts, starting sites and rules.
With Max choosing first this is the planar example in Question 1 of Garnier and Ziliotto (*Math. Oper. Res.*, 2023).

## The main theorems in Lean

| Paper | Lean declaration | File | Results from other works used |
| --- | --- | --- | --- |
| HJ Theorem 1.1 | `FiniteRange.HJ.homogenization_c2` | [`HJ/Assembly/C2Reduction.lean`](FiniteRange/HJ/Assembly/C2Reduction.lean) | Perron, stability, cone comparison, smoothing, affine reduction |
| HJ Theorem 1.2 | `FiniteRange.HJ.trap_counterexample` | [`HJ/Assembly/Noncoercive.lean`](FiniteRange/HJ/Assembly/Noncoercive.lean) | Perron, stability, Poisson processes |
| Games Theorem 1.1 (1) | `FiniteRange.Games.visit_convergence` | [`Games/Assembly/Visits.lean`](FiniteRange/Games/Assembly/Visits.lean) | pointwise ergodic theorem, in rank one only |
| Games Theorem 1.1 (1), visiting strategies | `FiniteRange.Games.linearVisits_of_pathwise` | [`Games/Assembly/PathwiseVisits.lean`](FiniteRange/Games/Assembly/PathwiseVisits.lean) | none |
| Games Theorem 1.1 (2) | `FiniteRange.Games.separate_signs` | [`Games/Assembly/HigherRank.lean`](FiniteRange/Games/Assembly/HigherRank.lean) | none |
| Games Theorem 1.1 (3) | `FiniteRange.Games.oriented_convergence` | [`Games/Assembly/OrientedLimit.lean`](FiniteRange/Games/Assembly/OrientedLimit.lean) | none |
| Games Theorem 1.1 (4), Min has one action | `FiniteRange.Games.max_only_convergence` | [`Games/Assembly/SingletonLimit.lean`](FiniteRange/Games/Assembly/SingletonLimit.lean) | subadditive ergodic theorem, self-bounding concentration |
| Games Theorem 1.1 (4), Max has one action | `FiniteRange.Games.min_only_convergence` | [`Games/Assembly/SingletonLimit.lean`](FiniteRange/Games/Assembly/SingletonLimit.lean) | subadditive ergodic theorem, self-bounding concentration |
| Games Theorem 1.2, $d=2$ | `FiniteRange.Games.Counterexample.planar_nonconvergence` | [`Shared/GameNonconvergence.lean`](FiniteRange/Shared/GameNonconvergence.lean) | two crossing estimates for critical oriented percolation |
| Games Theorem 1.2, $d=n+2$ | `FiniteRange.Games.Counterexample.game_nonconvergence` | [`Shared/GameNonconvergence.lean`](FiniteRange/Shared/GameNonconvergence.lean) | two crossing estimates for critical oriented percolation |
| Games Corollary 1.3 | `FiniteRange.Games.bernoulli_benchmark` | [`Games/Assembly/Benchmarks.lean`](FiniteRange/Games/Assembly/Benchmarks.lean) | none |

File paths are relative to [`FiniteRange/`](FiniteRange).

How to read the statements.
In the Hamilton–Jacobi theorems, `StandingHypotheses μ H` is (H1)–(H4), and `U` is the paper's $\bar H$.
The solutions come from an evolution `F ω`, which maps a time and an initial datum to a function on space.
`SolvesCauchy` says that it solves the equation, and `Homogenizes (F ω) U` says that the rescaled solutions converge to the solution of the effective equation for every uniformly continuous datum.
`AffineConclusion` collects the properties of $\bar H$ and the uniform estimate for affine data.
In the game theorems, `StandingHypotheses μ g M` says that the payoff field is measurable, bounded by `M`, stationary and of finite range.
`LinearVisits` is hypothesis 1 of Theorem 1.1, and `linearVisits_of_pathwise` derives it from one visiting strategy that is fast for every order of announcements.
`GameConvergence` is the conclusion of Theorem 1.1: a Lipschitz limit `h`, almost sure uniform convergence of both values, and convergence in every $L^a$.
`StrongDeviations` and `ExponentialDeviations` are the two deviation bounds, and `CounterexampleAt` is the conclusion of Theorem 1.2.

## All numbered results

The Hamilton–Jacobi paper has nine numbered results and the games paper eight.
Each row names one declaration; a result with several parts has one row per part.
The main theorems are in the table above.

**Hamilton–Jacobi paper.**

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Lemma 2.1, range | `FiniteRange.HJ.threshold_range` | At each slope the lower threshold $V$ is at most the upper threshold $U$, and both lie between the extremes of $H(p,\cdot)$. |
| Lemma 2.1, coercivity | `FiniteRange.HJ.level_coercivity` | $V$, and hence $U\ge V$, is coercive. |
| Lemma 2.1 (i) | `FiniteRange.Shared.AffineLaw.upper_later` | Let $f>U$ be continuous on a compact set of slopes. The probability that $b_s(x,q)>f(q)$ for some time $s\ge t$, position $\lvert x\rvert\le\beta s^\nu$ and slope $q$ in the set is at most $\exp(-A(\log t)^\ell)$ for every $A$ and all large $t$. |
| Lemma 2.1 (ii) | `FiniteRange.Shared.AffineLaw.lower_later` | The same for $b_s(x,q)<f(q)$, where $f<V$. |
| Proposition 2.2, tangent slopes | `FiniteRange.HJ.tangent_limit` | $b_t(0,p)\to U(p)$ in probability when $p$ lies on the boundary of a ball of slopes on which $U<U(p)$. |
| Proposition 2.2 | `FiniteRange.Shared.active_upper` | If $U$ varies on every neighborhood of $p$, then $b_t(0,p)\to U(p)$ in probability, given the tangent case of the previous row. |
| Proposition 2.2, for $V$ | `FiniteRange.Shared.active_lower` | The same for $V$. |
| Proposition 2.3 | `FiniteRange.HJ.boundary_body` | A compact strictly convex body around $p$ with $V<a$ and $U\ge b$ on its boundary. |
| Lemma 2.4 | `FiniteRange.HJ.affine_equality` | $V=U$ for every $\ell\ge1$. |
| Proposition 2.5 | `FiniteRange.HJ.affine_estimate` | The thresholds equal a deterministic, locally Lipschitz, coercive $\bar H$, with the uniform tail bound for affine data. |
| Lemma 3.1 | `FiniteRange.HJ.EvolutionData.contact` | A large decrease of a plane gives a function touching a translate of the plane from above that decreases at a fixed rate for short times. |
| Lemma 3.2 (i) | `FiniteRange.HJ.EvolutionData.law` | The moduli of $b_t$ in space, time and slope, together with its stationarity and boundedness. |
| Lemma 3.2 (ii), range | `FiniteRange.HJ.realized_plane_range` | $b_t(x,p)$ lies between the extremes of $H(p,\cdot)$. |

The declaration for Proposition 2.5 takes Perron's method, stability and comparison in a cone as hypotheses, and those for Lemmas 3.1 and 3.2 (i) take comparison in a cone.
The other rows take no result from other works.

**Percolation games paper.**

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Proposition 2.1 | `FiniteRange.Games.TranslateModel.high_rank_convergence` | In rank at least two, the spatial bound and the contact condition give equal thresholds and the uniform convergence of Theorem 1.1. |
| Proposition 3.1 | `FiniteRange.Games.TranslateModel.active_ball` | If the upper threshold varies on every neighborhood of $p$, then $b_n(x,p)$ converges to it in probability, uniformly for $\lvert x\rvert\le n$. |
| Proposition 3.1, for $V$ | `FiniteRange.Games.TranslateModel.active_floor` | The same for the lower threshold. |
| Proposition 3.2 | `FiniteRange.Games.TranslateModel.convex_boundary` | A compact convex body around $p$ with $V\le a$ and $U\ge b$ on its boundary. |
| Lemma 5.1 | `FiniteRange.Games.TranslateModel.low_rings` | Around every center there is a radius at which the values at the listed slopes are low on a whole annulus. |
| Proposition 6.1 | `FiniteRange.Games.stationary_line_qualitative_from_positive_means` | On a line, a one-sided bound on the increments of the discounted values gives the convergence of Theorem 1.1. |

The declaration for Proposition 6.1 takes the pointwise ergodic theorem as a hypothesis.
The other rows take no result from other works.

## What is assumed

The following published theorems are not proved here.
Each is a Lean proposition stating the theorem in the form used, and every theorem that needs it takes a proof of that proposition as a hypothesis.
The comparator challenges carry the same hypotheses.
The match between each Lean statement and its source has not been checked by a human.

**Hamilton–Jacobi paper.** Theorem 1.1 uses the first five and Theorem 1.2 uses the first two and the last.

- **Perron's method** (`FiniteRange.HJ.PerronX1`). Between an ordered continuous subsolution and supersolution, the supremum of the subsolutions between them has a subsolution as its upper envelope and a supersolution as its lower envelope. Bardi and Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of Hamilton–Jacobi–Bellman Equations* (Birkhäuser, 1997), Chapter V, Theorem 2.14, p. 304.
- **Stability** (`FiniteRange.HJ.StabilityX2`). A locally uniform limit of viscosity solutions is a viscosity solution. Same book, Chapter II, Proposition 2.2, p. 35.
- **Comparison in a cone** (`FiniteRange.HJ.ConeComparisonX3`). Let $H$ be $M$-Lipschitz in $p$ on the ball of radius $MT$, with a spatial modulus of the form $\omega(|x-y|)+\omega(|p||x-y|)$. Then a subsolution and a supersolution on the backward cone of speed $M$ and height $T$ that are ordered on its base are ordered inside it. Same book, Chapter III, Theorem 3.12, p. 156.
- **Smoothing** (`FiniteRange.HJ.TestSmoothingX9`). A function that is $C^1$ near a point is, on a small closed ball, the uniform limit of $C^2$ functions together with their first derivatives. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.4, Theorem 7, pp. 713–714.
- **Reduction to affine data** (`FiniteRange.HJ.C2ReductionX10`). Take one deterministic Hamiltonian with the regularity and growth of (H1)–(H2). If the solutions from every plane converge to the plane lowered by $t\bar H(p)$, then the solutions from every uniformly continuous datum converge to the solution of the effective equation. Davini and Kosygina, *Calc. Var. Partial Differential Equations* 56 (2017), Theorem 3.1, with zero diffusion (pp. 9–10 of arXiv:1608.01893v2).
- **Poisson processes** (`FiniteRange.HJ.MarkedPoissonX8`). For summable intensities there is a marked Poisson point process on $\mathbb R^d$ with Poisson counts and independent restrictions to disjoint sets. Last and Penrose, *Lectures on the Poisson Process* (Cambridge University Press, 2017), Definition 3.1, Theorem 3.6 and Theorem 5.2.

**Percolation games paper.** Theorem 1.1 uses the first three, and Theorem 1.2 uses the next two.

- **Pointwise ergodic theorem** (`FiniteRange.Games.X6Pointwise`). For a measure-preserving map $T$ and an integrable $f$, the averages of $f\circ T^j$ converge almost surely to the conditional expectation of $f$ given the invariant σ-field. Hochman, *Notes on ergodic theory*, Theorem 4.3.1, p. 34. In the main theorems it is used only when $L$ has rank one. It is also used in Proposition 6.1 and in Section 7, for one-player games under stationarity alone.
- **Subadditive ergodic theorem** (`FiniteRange.Games.X14Subadditive`). For a measure-preserving map $T$ and integrable $f_n$ with $f_{n+m}\le f_n+f_m\circ T^n$ and $\mathbb Ef_n\ge-Bn$, the ratios $f_n/n$ converge almost surely to an invariant limit with mean $\inf_n\mathbb Ef_n/n$. Kingman, *Ann. Probab.* 1 (1973), 883–909, Theorem 1, p. 885, in its nonergodic form. Used for case 4.
- **Self-bounding concentration** (`FiniteRange.Games.X15SelfBounding`). For independent coordinates, a nonnegative $f$ and functions $f_i\le f$ not depending on coordinate $i$ with $\sum_i(f-f_i)^2\le b$, the upper tail satisfies $\mathbb P(Z\ge\mathbb EZ+s)\le\exp(-s^2/(2b))$. Boucheron, Lugosi and Massart, *Electron. J. Probab.* 14 (2009), Definition 3 and Theorem 1, pp. 1886–1887. Used for case 4.
- **Critical rectangle crossings** (`FiniteRange.Games.Counterexample.X10CriticalRectangles`). For critical oriented bond percolation in the plane there are widths $w_m\to\infty$ and $c>0$ with the following crossing probabilities. A $3w_m\times m$ rectangle is crossed horizontally, and a $w_m\times3m$ rectangle vertically, with probability at least $c$. A $3w_m\times m$ rectangle is crossed vertically with probability at most $1-c$. Duminil-Copin, Tassion and Teixeira, *Probab. Theory Related Fields* 171 (2018), Theorem 1.3 and (3.2) (pp. 4 and 14 of arXiv:1610.10018v1).
- **Crossing upper bound** (`FiniteRange.Games.Counterexample.X12CrossingUpper`). For each fixed integer $A>1$, a $w_m\times Am$ rectangle is crossed horizontally with probability at most $1-c(A)$. Same paper, Remark 2.5 (p. 14 of arXiv:1610.10018v1).
- **Sublinear width** (`FiniteRange.Games.Counterexample.X13SublinearWidth`). The same widths satisfy $w_m\le Cm^{1-\epsilon}$. Same paper, Remark 4.4, (4.14) (p. 21 of arXiv:1610.10018v1). It is used only for the closing remarks of Section 8, which show that the game of Theorem 1.2 violates the hypotheses of Proposition 2.1.

## Scope

- **Theorem 1.1 of the Hamilton–Jacobi paper** is stated for the solutions given by the evolution `F ω`. The statement does not itself assert that these are the only solutions of the $\varepsilon$-problem.
- **Test functions.** Viscosity solutions are defined with $C^1$ test functions. The reduction of Davini and Kosygina is stated with $C^2$ test functions, as in their paper, and the library passes between the two with the smoothing hypothesis.
- **Rules.** Theorem 1.1 of the games paper is stated for one announcement rule at a time.
- **Critical percolation.** Theorem 1.2 of the games paper is stated for every bond probability `p` and widths `w` that satisfy the two crossing hypotheses. The cited theorem supplies them at the critical probability.
- **Rank one.** In case 1 with $L$ of rank one, the pointwise ergodic theorem is assumed for the law of the payoff field along the line.

## Checking the proofs

- **No `sorry`.** The library contains no `sorry`, `admit` or `axiom`, and CI checks this.
- **Standard axioms only.** [`Audit.lean`](Audit.lean) visits all 7733 declarations of the library and checks that each depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **Independent check of the statements.** [`FiniteRangeAudit/HJ/Challenge.lean`](FiniteRangeAudit/HJ/Challenge.lean) and [`FiniteRangeAudit/Games/Challenge.lean`](FiniteRangeAudit/Games/Challenge.lean) restate the eleven theorems of the first table, with the same hypotheses. They import only Mathlib and verbatim copies, under [`FiniteRangeAudit/Vocabulary`](FiniteRangeAudit/Vocabulary), of every definition the statements use. The matching `Solution.lean` files import the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that each pair states the same theorems with the same definitions and that the proofs use only the standard axioms. Both the Lean kernel and the independent nanoda kernel must accept the proofs.
- **Continuous integration.** The **CI** workflow builds the library, checks for `sorry` and runs the axiom audit. The **Comparator** workflow runs the two comparator pairs. Both run on every push to `main` that changes more than Markdown files.

## Building

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get              # download the compiled Mathlib
lake build                      # build the library
lake env lean Audit.lean        # axiom audit
lake build FiniteRangeAudit     # the comparator pairs
```

The toolchain is Lean `v4.32.0` ([`lean-toolchain`](lean-toolchain)), and Mathlib is pinned at commit `81a5d257` in [`lakefile.lean`](lakefile.lean).
The comparator itself is run as in [`.github/workflows/comparator.yml`](.github/workflows/comparator.yml).

## Repository layout

| Path | Contents |
| --- | --- |
| [`FiniteRange/HJ`](FiniteRange/HJ) | The Hamilton–Jacobi paper: viscosity solutions, comparison, the counterexample, and the final steps in `Assembly/` |
| [`FiniteRange/Games`](FiniteRange/Games) | The percolation games paper, with the final steps in `Assembly/` |
| [`FiniteRange/Shared`](FiniteRange/Shared) | The tail thresholds and other arguments common to both papers, and the later steps of the Hamilton–Jacobi proof |
| [`FiniteRange.lean`](FiniteRange.lean) | Imports the whole library |
| [`Audit.lean`](Audit.lean) | The axiom audit |
| [`FiniteRangeAudit`](FiniteRangeAudit) | The comparator pairs |
| [`paper`](paper) | The two papers as PDFs |
| [`.github/workflows`](.github/workflows) | The CI and Comparator workflows |

## How this was built

Both papers are AI-generated.
The Lean code was written with AI assistance, using models from OpenAI (GPT) and Anthropic (Claude), under the direction of Ahmed Bou-Rabee.
Every proof is checked by the Lean kernel.
