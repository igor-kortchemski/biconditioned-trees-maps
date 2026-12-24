# Large deviation local limit theorems and limits of biconditioned planar maps

**24 December 2026, source commit `4dc8011`: GitHub Actions CI passed ([run](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669612230)), and the official Palomar full mechanical preflight (pipeline `d066dab`) passed for all eight entries, with the Lean kernel, con-ron and NanoDa accepting: [main](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669660177), [walks](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669679582), [bridges](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669698442), [maps](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669716720), [walks-ii](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669733310), [trees-ii](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669749752), [maps-ii](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669767665), [stable-weights](https://github.com/igor-kortchemski/biconditioned-trees-maps/actions/runs/51669783915). Later commits change documentation only. These preflights are the submitter's, distinct from Palomar's own verification of a submitted commit.**

Lean 4 and Mathlib formalization of the paper by Igor Kortchemski and Cyril Marzouk,
*Annals of Applied Probability* 33(5) (2023), 3755–3802. The formalization follows the published
version and numbering. The arXiv title is *Large deviation Local Limit Theorems and limits of
biconditioned Trees and Maps*. [Published paper](https://doi.org/10.1214/22-AAP1906) · [arXiv:2101.01682v3](https://arxiv.org/abs/2101.01682v3)

**All 40 numbered statements, excluding remarks, are proved using only `propext`, `Classical.choice` and `Quot.sound`. The library and Solutions have zero `sorry` holes.**

**The Brownian sphere limits (Theorems 1.2, 5.2 and 5.4 (i), (ii)) and Theorem 5.5 assume no
invariance principle.** The limit is the Brownian sphere constructed in
[brownian-map-lean](https://github.com/igor-kortchemski/brownian-map-lean). **Theorem 5.4 (iii) is
conditional on `MapTreeLimit`**, the convergence to the Brownian continuum random tree of maps with
prescribed face degrees and a large boundary (Marzouk, *Ann. H. Lebesgue* 5 (2022), Theorem 1.3).
[Hypothesis in Lean](BiconditionedTreesMaps/Defs/MapsTreeLimit.lean#L20) · [Role of the hypothesis](FORMALIZATION_REPORT.md#map-limits)

## Main results

The paper uses large-deviation local limits for random walks to analyze bridges, then
uses tree encodings and face-degree estimates to derive geometric limits for maps with
two prescribed size parameters.

| Paper result | Lean declarations | Conclusion |
| --- | --- | --- |
| Theorem 1.1 (i)–(iii) | [Walk local limits](BiconditionedTreesMaps/Statements/Walks.lean#L22) | Uniform Gaussian local limits for interior, sublinear and superlinear endpoints. |
| Theorem 1.2 | [`theorem_1_2`](BiconditionedTreesMaps/Statements/MapsUnconditional.lean#L79) | Uniform bipartite maps with prescribed edge and vertex counts converge in law to the Brownian sphere. |
| Theorem 2.4 | [`theorem_2_4`](BiconditionedTreesMaps/Statements/Walks.lean#L53) | Uniform Gaussian local limit for sublinear negative deviations beyond the stable norming. |
| Theorem 3.2 | [(i)](BiconditionedTreesMaps/Statements/WalksII.lean#L49), [(ii)–(iii)](BiconditionedTreesMaps/Statements/Walks.lean#L85) | Brownian bridge limits and square-sum asymptotics in the three interior-tilt regimes. |
| Theorem 3.3 | [(i)–(ii)](BiconditionedTreesMaps/Statements/Walks.lean#L108), [(iii)](BiconditionedTreesMaps/Statements/WalksII.lean#L107) | Stable or Brownian bridge limits, and a single macroscopic jump in the condensation regime. |
| Theorem 4.3 | [(i), (iii)](BiconditionedTreesMaps/Statements/TreesII.lean#L18), [(ii)](BiconditionedTreesMaps/Statements/Trees.lean#L44) | Brownian excursion and square-sum limits for trees conditioned on size and leaf count. |
| Theorem 4.4 | [(i)–(iii)](BiconditionedTreesMaps/Statements/TreesII.lean#L49) | Excursion and square-sum limits for finite, negative and positive normalized leaf excess at the boundary. |
| Theorem 5.2 | [Parts (i)–(iii)](BiconditionedTreesMaps/Statements/MapsUnconditional.lean#L31) | Brownian sphere limits for Boltzmann maps in the three interior-tilt regimes. |
| Theorem 5.4 | [Parts (i)–(iii)](BiconditionedTreesMaps/Statements/MapsUnconditional.lean#L90) | Brownian sphere limits at the boundary and, conditional on `MapTreeLimit`, the Brownian continuum random tree limit in the condensation regime. |
| Theorem 5.5 | [`theorem_5_5`](BiconditionedTreesMaps/Statements/MapsUnconditional.lean#L153) | Tightness and exclusion of a deterministic limit in the finite-excess stable regime. |

The report documents twelve corrections and reading choices, including the finite-variance
condensation threshold, the scale of the condensed tree path and the associated distance scale
for maps. It also maps each numbered statement to its declaration and Comparator entry.
[Corrections](FORMALIZATION_REPORT.md#corrections-to-the-paper) · [Full correspondence](FORMALIZATION_REPORT.md#statement-correspondence)

## Where to start

- [Main-results Challenge](BiconditionedTreesMapsChallengeMain.lean) for Theorems 1.1 and 1.2, the two theorems of the introduction, in one Mathlib-only file. Its configuration [`main/comparator.json`](main/comparator.json) is the entry for the Palomar submission.
- [Public theorem statements](BiconditionedTreesMaps/Statements) for the frozen Lean declarations and their proof entry points.
- [Walk Challenge](BiconditionedTreesMapsChallenge.lean) for a Mathlib-only presentation of the local limits, tilting and the Appendix statements.
- [Tree Challenge](BiconditionedTreesMapsChallengeTreesII.lean) for the discrete Vervaat rotation and compatible-size limits.
- [Map Challenge](BiconditionedTreesMapsChallengeMaps.lean) for finite maps, the metric-measure laws and the Brownian sphere.
- [Seven further Comparator configurations](FORMALIZATION_REPORT.md#comparator-entries), which together cover all 40 statements, for the entry files and deliberate Challenge holes.

## Verify

Install Git and Lean via [elan](https://leanprover-community.github.io/install/project.html).
The committed toolchain and Lake manifest pin Lean v4.35.0, Mathlib v4.35.0 at
`56a005855ea17e0b0958f73ec801ae140b0a1679`,
[random-trees-lean v1.1.3](https://github.com/igor-kortchemski/random-trees-lean/tree/00c8fa9588371dbdf4b4badb2f446110bf65d920)
(the Lake dependency `bgw`),
[brownian-map-lean v0.2.0](https://github.com/igor-kortchemski/brownian-map-lean/tree/07325bb0267b1f2f2d9bcab68c39e87285e96d1d)
and [levy-looptrees-maps](https://github.com/igor-kortchemski/levy-looptrees-maps/tree/4b7fa25f0476f054d0e64ef719c759f8b61ee109). Open the cloned folder in VS Code with the Lean 4 extension.

```sh
git clone https://github.com/igor-kortchemski/biconditioned-trees-maps.git
cd biconditioned-trees-maps
lake exe cache get
lake build BiconditionedTreesMaps
```

For a local comparison on Linux with bubblewrap, use `lake comparator --config main/comparator.json`
for the main results. For another entry, pass its configuration from the repository root.
[Lake Comparator documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

The CI workflow builds the library and eight Solutions, treating warnings in the project's
own modules as errors, elaborates
the eight Challenges, and checks the axioms of the 40 paper declarations and of the eight map
theorems stated under `MapInvariancePrinciple`. Comparator
matches the Challenge and Solution statements and their selected definitions and checks
the permitted axioms. The separate manual Palomar workflow runs the official full
mechanical preflight for a selected entry.
[CI workflow](.github/workflows/lean_action_ci.yml) · [Palomar workflow](.github/workflows/palomar.yml)

On 24 December 2026 this version was built from a clean clone, with the dependencies fetched
from their public repositories. All 48 theorems reported only the permitted axioms, and all
eight entries passed the local comparison and kernel replays.
[Verification record and axiom check](FORMALIZATION_REPORT.md#verification)

## How it was made

Igor Kortchemski, a coauthor of the paper, directed the work. GPT-6.2 Sol (OpenAI),
Kimi K3.1 (Moonshot AI) and DeepSeek worked on Lean code. Claude coordinated the work
and ran audits, including Sonnet re-audits of every main proof. GPT-6.3 Astra and Gemini
reviewed statements. The author approved the eight map statements without the invariance
principle; Astra acted under the author's delegation for the approval of the others.
The Lean kernel checks the proofs. No human review of the proofs is claimed.
[Process and approvals](FORMALIZATION_REPORT.md#formalization-process)

## License and citation

Copyright 2026 Igor Kortchemski, the responsible maintainer. The formalization is licensed
under Apache-2.0. The paper is excluded from that license and is absent from the repository.
Cite the formalization with its repository commit and cite the published paper for the
mathematical results. Issues and pull requests are welcome.
[License](LICENSE) · [Citation metadata](CITATION.cff) · [Issues](https://github.com/igor-kortchemski/biconditioned-trees-maps/issues)
