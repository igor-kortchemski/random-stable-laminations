# Random stable laminations of the disk

[![CI](https://github.com/igor-kortchemski/random-stable-laminations/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/random-stable-laminations/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The official Palomar full mechanical preflight passed on release `v1.0.1` (commit `3a44045`):
Comparator ("Your solution is okay!"), Lean's kernel, con-ron and NanoDa accepted the solution. The
CI badge above shows the build of the current `main`.

Lean 4 formalization of *Random stable laminations of the disk* by Igor Kortchemski
([arXiv:1106.0271v4](https://arxiv.org/abs/1106.0271v4)), published in *Ann. Probab.* 42 (2014),
no. 2, 725–759, [doi:10.1214/12-AOP799](https://doi.org/10.1214/12-AOP799), with the same numbering.
**Every numbered statement of the paper is stated in the paper's form and proved: 56 Lean
declarations (10 in the main file, 46 in the file of the other results), often derived from the
`BGW.Laminations` layer of the random-trees library. The proofs use only the axioms `propext`,
`Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](StableLaminations/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

Boltzmann dissections of the polygon, coded by a critical offspring distribution $\mu$ with $\mu_1=0$ satisfying
$(H_\theta)$ with $1<\theta\le2$, converge in distribution, for the Hausdorff topology on compact
subsets of the closed disk, to a random lamination of the disk coded by the normalized excursion
of the spectrally positive $\theta$-stable Lévy process (the Brownian triangulation at
$\theta=2$). The six results below are compared with a Mathlib-only statement file.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 3.1, $\theta=2$ | `StableLaminations.theorem_3_1_brownian` | along the sizes $n$ with $Z_n>0$, Boltzmann dissections converge in law to the Brownian lamination $L(\mathbf e)$ |
| Theorem 3.1, $1<\theta<2$ | `StableLaminations.theorem_3_1_stable` | they converge in law to the $\theta$-stable lamination $L(X^{\mathrm{exc}})$ |
| Theorem 4.5 | `StableLaminations.theorem_4_5` | for $1<\theta<2$, the chord relations $\simeq^{X^{\mathrm{exc}}}$ (first return) and $\approx^{H^{\mathrm{exc}}}$ (height process) coincide almost surely |
| Theorem 5.1, endpoints | `StableLaminations.theorem_5_1_endpoints` | for $1<\theta\le2$, almost surely the set $A$ of endpoints of the chords coded by $\simeq^{X^{\mathrm{exc}}}$ (points $e^{-2i\pi s}$ with $s\simeq t$, $e^{-2i\pi t}\ne e^{-2i\pi s}$) has Hausdorff dimension $1-1/\theta$ |
| Theorem 5.1, lamination | `StableLaminations.theorem_5_1_lamination` | for $1<\theta\le2$, almost surely $\dim_H L(X^{\mathrm{exc}})=2-1/\theta$ |
| Theorem 5.1, faces | `StableLaminations.theorem_5_1_faces` | for $1<\theta<2$, almost surely, for every face $V$ of $L(X^{\mathrm{exc}})$ (a connected component of the closed disk minus the lamination), $\dim_H(\overline V\cap\mathbb S^1)=1/\theta$ |

The other numbered results (all in
[StatementsAux.lean](StableLaminations/StatementsAux.lean)), by paper number and Lean name in the
namespace `StableLaminations`:

| Paper | Lean |
| --- | --- |
| Definition 1.1 | `definition_1_1_dissection`, `definition_1_1_faces` |
| Definitions 1.2, 1.3, 1.6 | `definition_1_2`, `definition_1_3`, `definition_1_6` |
| Proposition 1.4 | `proposition_1_4_i`, `proposition_1_4_ii` |
| Proposition 1.7 | `proposition_1_7_i`, `proposition_1_7_ii` |
| Proposition 1.8, Lemma 1.9 | `proposition_1_8`, `lemma_1_9` |
| Proposition 2.1 | `proposition_2_1` |
| Definitions 2.2, 2.4, 2.7, 2.11, 2.13 | `definition_2_2`, `definition_2_4`, `definition_2_7`, `definition_2_11`, `definition_2_13` |
| Proposition 2.5, Remarks 2.6, 2.8 | `proposition_2_5`, `remark_2_6`, `remark_2_8` |
| Propositions 2.9, 2.10, 2.12, 2.14, 2.15 | `proposition_2_9`, `proposition_2_10`, `proposition_2_12`, `proposition_2_14`, `proposition_2_15` |
| Remark 3.2 | `remark_3_2_i`, `remark_3_2_i_limit`, `remark_3_2_ii`, `remark_3_2_ii_limit` |
| Theorem 3.3 | `theorem_3_3_i`, `theorem_3_3_ii` |
| Coupling of Section 3.2 | `exists_isLeafSkorokhodCoupling` |
| Propositions 3.4, 3.5 | `proposition_3_4`, `proposition_3_5` |
| Lemmas 3.6–3.9 | `lemma_3_6`, `lemma_3_7`, `lemma_3_8`, `lemma_3_9` |
| Proposition 3.10 | `proposition_3_10` |
| Propositions 4.1, 4.2, 4.4, Remark 4.3 | `proposition_4_1`, `proposition_4_2`, `proposition_4_4`, `remark_4_3_i`, `remark_4_3_ii` |
| Proposition 5.3, Lemma 5.4 | `proposition_5_3`, `lemma_5_4` |

The main file also contains the two cases of $(H_\theta)$ stated in Section 1
(`hTheta_of_finiteVariance`, `hTheta_of_tail`) and the almost sure identification of the Brownian
lamination with the lamination coded by $X^{\mathrm{exc}}$ at $\theta=2$
(`brownian_compacts_ae`, `brownian_codedEndpoints_ae`). Remarks 1.5, 2.3, 3.2(iii) and 5.2 make no
mathematical claim and have no Lean statement.

## Corrections and departures

The report's [Substantive differences](FORMALIZATION_REPORT.md#substantive-differences) and
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper) list every departure:
maximality in Definition 2.2 and Proposition 2.5 is read as maximality of the chord family (the
literal reading makes Proposition 2.5 false); the map $\varphi$ of Lemma 1.9 is represented by its
unique inverse coder; the coupling of Section 3.2 is a hypothesis predicate, shown non-vacuous;
some hypotheses of Propositions 3.4, 3.5 and Lemmas 3.6–3.8 are kept but unused. The formalization
found three errors in the paper's arguments (the converse in the proof of Theorem 4.5, the upper
Minkowski step in the proof of Theorem 5.1, and the literal maximality of Definition 2.2) and
several typographical errors; no statement of Theorems 3.1, 4.5 or 5.1 is changed by them.

## Where to start

- [Challenge.lean](Challenge.lean): the six compared results with every definition they reach,
  importing only Mathlib. Its `sorry`s are deliberate holes, filled by
  [Solution.lean](Solution.lean): the six statements, construction facts used inside definitions,
  and the J1 metric instance of the Skorokhod space, which the compared theorem
  `BGW.Skorokhod.dist_eq_j1Dist` pins to the J1 distance. Four more compared theorems make the
  laws of Theorem 4.5 well defined: the normalized excursion measure has mass one
  (`isProbabilityMeasure_unitExcursionMeasure`), the cutoffs of the height process converge
  (`isUniversalHeightSeq_heightEps`), the height process has a continuous version almost surely
  (`ae_exists_isExcursionHeightVersion_unit`) and the excursion–height pairing is measurable
  (`measurable_excursionPair`).
- [Statements.lean](StableLaminations/Statements.lean) and
  [StatementsAux.lean](StableLaminations/StatementsAux.lean): the main results and the other
  numbered results.
- [Defs.lean](StableLaminations/Defs.lean) and [DefsAux.lean](StableLaminations/DefsAux.lean): the
  definitions added here.
- [Proofs/](StableLaminations/Proofs): one module per result.
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.0.1, a Lake
  dependency): the Skorokhod space, stable processes and excursions, plane trees, polygon
  dissections and the `BGW.Laminations` layer.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.0.1` (commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`), all locked in
[lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/random-stable-laminations.git
cd random-stable-laminations
lake exe cache get
lake build --wfail StableLaminations Solution
lake build Challenge
```

Do not run `lake update`. To print the axioms of the six compared results (each should list only
`propext`, `Classical.choice` and `Quot.sound`):

```bash
{ echo 'import StableLaminations'
  printf '#print axioms StableLaminations.%s\n' theorem_3_1_brownian theorem_3_1_stable \
    theorem_4_5 theorem_5_1_endpoints theorem_5_1_lamination theorem_5_1_faces; } > ../axioms.lean
lake env lean ../axioms.lean
```

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
from the clone. The output folder must lie outside the checkout and be new or empty. The script
builds `Challenge` and `Solution`, exports both with the toolchain's `leanexport`, checks that
the declarations of [comparator.json](comparator.json) match and use only the permitted axioms,
replays the Solution in `leanchecker` and NanoDa, and writes logs and `result.json` there. It
runs without the Linux sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the builds above and checks the axioms of
the 56 declarations of the two statement files; it does not run Comparator. To browse the code,
open the cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, the
author of the paper. The statements were checked against the paper by independent audits and
approved by the author before proof work, then fixed, and every proof was checked against them.
The Lean kernel checks the proofs; no human line-by-line review of the proofs is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/random-stable-laminations/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
