# Formalization report

Lean 4 formalization of *Random stable laminations of the disk* by Igor Kortchemski.

## Purpose and scope

This report records coverage of the mathematical results in the paper and the substantive differences between the written and the formal arguments. Results are cited by their numbers in the paper.

- **Paper and version:** I. Kortchemski, *Random stable laminations of the disk*, arXiv:1106.0271v4. SHA-256 of the files read: e-print as downloaded `4c9e1fcb444742e187d433c3a9028378590d49c67369b5b695cc124efb1c6569`; main source file `aop799.tex` `50468705040db47d3fb0da140620f9c2475b0b7eda3fc83b44e233d79b6a79fd`; PDF `abf70f18642ed39f761ba42f0586a0a00e471083eeb1998bc67cec72731d4f9b`. The statements were read from the source file; the printed numbering was checked against the PDF text.
- **Publication status:** published, Ann. Probab. 42(2), 725–759 (2014), DOI 10.1214/12-AOP799. arXiv v4 is the same as the published version, as answered by the author. Locations of errors below are given in v4.
- **Declared formalization scope:** every numbered statement of the paper (definitions, propositions, lemmas, theorems, and the results cited from the literature that the paper numbers: Proposition 1.7, Proposition 2.1, Proposition 2.5, Theorem 3.3). Unnumbered claims of the introduction (for example the `p`-angulations, "our results carry over") are outside the scope.
- **Remarks with no mathematical claim (no Lean statement):** Remark 1.5 (announces the use of (H_θ)), Remark 2.3 (convention on viewpoints), Remark 3.2 (iii) (an open question, not a claim), Remark 5.2 (comment on the proof route). Remark 4.6 restates Proposition 1.7 and Theorem 4.5, which are covered. The other remarks (2.6, 2.8, 3.2 (i)–(ii), 4.3) contain claims and are formalized.
- **Lean repository:** this repository; cite the commit used.
- **Lean/Mathlib versions:** Lean 4.35.0; Mathlib at tag v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`). Library and namespace: `StableLaminations`.
- **Dependency:** random-trees-lean v1.0.1, pinned to commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3` (`https://github.com/igor-kortchemski/random-trees-lean.git`, package `bgw`). Its optional layer `BGW.Laminations` already treats this paper; most results below are proved from it.

All 56 declarations (10 in `Statements.lean`, 46 in `StatementsAux.lean`) are proved. No main result is unproved and no `sorry` remains (`grep` over the sources, and the build in "Verification and assumptions").

## Result correspondence

Declarations are in the namespace `StableLaminations`. "Main" = `Statements.lean`; all other rows are in `StatementsAux.lean`. Every row has Coverage `Complete`. Proof correspondence: **Library** = the paper's statement is obtained from `random-trees-lean` after a bridge to the paper's formulation (a library route, not the paper's written argument); **New** = argued in this project (see D5); **Local** = direct proof following the written argument.

| ID | Paper result | Lean declaration(s) | Proof correspondence | Notes |
| --- | --- | --- | --- | --- |
| 1.1 | Dissections, faces, degrees | `definition_1_1_dissection`, `definition_1_1_faces` | New | Combinatorial dissections correspond bijectively to the geometric dissections of `P_{n+1}`; faces (next-dart orbits) to components of the complement in the polygon, with `deg` as the number of surrounding sides |
| 1.2 | Trees | `definition_1_2` | Library | Plane trees are the paper's Ulam–Harris trees |
| 1.3 | Galton–Watson law | `definition_1_3` | Library | |
| 1.4 | Boltzmann dissection / conditioned tree | `proposition_1_4_i`, `proposition_1_4_ii` | Library | See D2 for (ii) |
| 1.6 | Height process, Łukasiewicz path | `definition_1_6` | Library | |
| 1.7 | Children via `W` and `H` | `proposition_1_7_i`, `proposition_1_7_ii` | New | (ii) read with `s_i` (typo, see Corrections) |
| 1.8 | Dissection coded by a path | `proposition_1_8` | Library | |
| 1.9 | `D(W(φ(ω))) = ω` | `lemma_1_9` | New | See D2 |
| 2.1 | Chaumont's identification | `proposition_2_1` | Library | |
| 2.2 | Geodesic lamination | `definition_2_2` | New | Maximality is in `proposition_2_5`; see D1 |
| 2.4 | Brownian excursion and `~` | `definition_2_4` | Library | |
| 2.5 | `L(e)` is a maximal lamination | `proposition_2_5` | Library | Maximality read as maximality of the chord family; see D1 |
| 2.6 | Faces of `L(e)` are triangles; circle in `L(e)` | `remark_2_6` | Library | |
| 2.7 | Relation `≃^Z` | `definition_2_7` | Local | |
| 2.8 | Remark on `≃^Z` | `remark_2_8` | Local | |
| 2.9 | `L(Z)` is a lamination under (H1)–(H4) | `proposition_2_9` | Library | |
| 2.10 | `X^exc` satisfies (H0)–(H4) | `proposition_2_10` | Library | |
| 2.11 | The `θ`-stable lamination | `definition_2_11` | Library | |
| 2.12 | Identifications | `proposition_2_12` | Library | Hypothesis `(α, β) ≠ (0, 1)` kept as in the paper |
| 2.13 | The set `E_1` | `definition_2_13` | Local | Relation symmetrised with the diagonal |
| 2.14 | Approximation by jump chords | `proposition_2_14` | Library | |
| 2.15 | `L(X^exc)` is the closure of jump chords | `proposition_2_15` | Library | |
| 3.1 | Main convergence theorem | Main: `theorem_3_1_brownian` (θ = 2), `theorem_3_1_stable` (1 < θ < 2) | Library | Along sequences of admissible sizes; see Definitions |
| 3.1 | The two cases of (H_θ) | Main: `hTheta_of_finiteVariance`, `hTheta_of_tail` | Library | The paper's description of (H_θ); see Definitions |
| 3.2 (i) | Uniform triangulations, Aldous' theorem | `remark_3_2_i`, `remark_3_2_i_limit` | New | Law of `P^μ_n` is uniform on triangulations of `P_{n+1}`; limit from Theorem 3.1 |
| 3.2 (ii) | Uniform dissections | `remark_3_2_ii`, `remark_3_2_ii_limit` | Library | |
| 3.3 | Leaf-conditioned limit theorem (cited) | `theorem_3_3_i`, `theorem_3_3_ii` | Library | Admissible `n → ∞` |
| 3.2 coupling | Coupling of Section 3.2 | `exists_isLeafSkorokhodCoupling` (definition `IsLeafSkorokhodCoupling`) | Library | See D3 |
| 3.4 | θ = 2, a.s. convergence | `proposition_3_4` | Library | See D3, D4, D5 |
| 3.5 | 1 < θ < 2, a.s. convergence | `proposition_3_5` | Library | See D3, D4 |
| 3.6 | Approximation of a jump chord | `lemma_3_6` | New | Not stated in the library (only a private lemma); see D3, D4, D5 |
| 3.7 | `L(X^exc) ⊆ K` | `lemma_3_7` | Library | See D4 |
| 3.8 | `K ⊆ L(X^exc)` | `lemma_3_8` | Library | See D4 |
| 3.9 | Faces are open convex; `Γ` not a singleton, `1 ∉ Γ` | `lemma_3_9` | Local | |
| 3.10 | Faces and jump times | `proposition_3_10` | Local | |
| 4.1 | Height process at jump times | `proposition_4_1` | Library | Stated for `X` (law `stableLocalLaw`) |
| 4.2 | Pairs of equal height | `proposition_4_2` | Library | |
| 4.3 | `X^exc`, `H^exc` versions | `remark_4_3_i`, `remark_4_3_ii` | Library | Parts (1) and (2) |
| 4.4 | Cardinality of classes | `proposition_4_4` | Library | |
| 4.5 | `≃^{X^exc}` and `≈^{H^exc}` coincide | Main: `theorem_4_5` | Library | Route differs from the written proof; see D6 |
| 5.1 | `dim A = 1 − 1/θ` | Main: `theorem_5_1_endpoints` (1 < θ ≤ 2) | New | Coded set `A`; see D5 |
| 5.1 | `dim L(X^exc) = 2 − 1/θ` | Main: `theorem_5_1_lamination` (1 < θ ≤ 2) | Library | |
| 5.1 | Faces: `dim(V̄ ∩ 𝕊¹) = 1/θ` | Main: `theorem_5_1_faces` (1 < θ < 2) | Library | |
| 5.1 (θ = 2) | `L(X^exc)` and `L(e)` agree a.s. | Main: `brownian_compacts_ae` | New | Needed to read Theorem 3.1 and Theorem 5.1 at θ = 2 |
| 5.1 (θ = 2) | Coded endpoint sets agree a.s. | Main: `brownian_codedEndpoints_ae` | New | |
| 5.3 | Dimension of ladder sets | `proposition_5_3` | Library | Hausdorff and upper Minkowski dimension |
| 5.4 | Dimension of `F̂_a` | `lemma_5_4` | Library | Hausdorff and upper Minkowski dimension |

The two θ = 2 identifications and the two (H_θ) sufficient conditions are not numbered in the paper; they are in the main file because they are needed to read Theorems 3.1 and 5.1 at θ = 2 and (H_θ) as the paper states it.

## Definitions and conventions

Semantic dependencies of the statements (`Defs.lean`, `DefsAux.lean`, and the definitions of `random-trees-lean` they use):

- **Orientation.** Boundary points are `exp(−2iπt)`, as in the paper's lamination `L`. The paper's polygon `P_m` has the `m`-th roots of unity `exp(2iπk/m)`; the library's polygon dissections use the complex-conjugate vertices `exp(−2iπk/m)`. `definition_1_1_dissection` identifies the combinatorial dissections with the dissections of the paper's polygon (`polygonVertex`, `IsPolygonDissection`); the law in Theorem 3.1 is stated in the library orientation, which differs from the paper's by complex conjugation (the Boltzmann weights are conjugation-invariant; the limit laws are the same).
- **Closures versus unions.** The paper's `L(Z)` is a union of chords; the formal `cadlagCompacts` and `brownianLamination` are closed. `chordUnion` is the union without closure. `proposition_2_5` states that the union equals the closed set, and `proposition_2_15` that it is the closure of the union over `E_1`.
- **Spaces.** Compact sets of the closed disk are `NonemptyCompacts ClosedDisk` with the Hausdorff topology (the empty set is excluded, which matters only for the empty union in Definition 2.2). `toPlane` reads such a set in `ℂ`. Laws are those of the library: `levyExcLaw θ` for `X^exc`, `excLaw θ` for `(X^exc, H^exc)`, `stableLocalLaw θ` for `X`.
- **Assumption (H_θ).** `HTheta μ θ := μ 1 = 0 ∧ ∃ a, StableDomain μ θ a`: `μ` is critical with `μ 1 = 0`, and its centred walk, normed by some sequence `a`, converges to the `θ`-stable law normalised as in Section 2 (`E[exp(−λ X_1)] = exp(λ^θ)`), `1 < θ ≤ 2`. This is the domain-of-attraction formulation of the paper. The paper's two cases are proved as sufficient conditions: `hTheta_of_finiteVariance` (θ = 2, finite second moment) and `hTheta_of_tail` (`P[X ≥ j] = j^{-θ} L(j)` with `L` slowly varying, `1 < θ ≤ 2`). For θ = 2 the domain of attraction is slightly larger than finite variance, so the formal hypothesis is at least as general as the paper's.
- **Theorem 3.1 along sequences.** The paper states convergence along "every `n ≥ 2` such that the definition makes sense". The formal statement is for every sequence `q → ∞` of sizes with `dissectionNormalizer μ (q k) > 0`; the Boltzmann law is `boltzmannDissectionLaw`. The two statements are equivalent for convergence of the full sequence of admissible sizes. No aperiodicity is assumed.
- **Admissibility and the leaf clock.** `LeafAdmissible μ n` means `P_μ[λ(τ) = n] ≠ 0`; `leafClockDeviation` is `sup_t |Λ(⌊ζ t⌋)/m − t|`, with `m = n` in Theorem 3.3 and `m = n + 1` in the coupling of Section 3.2, as in the paper.
- **The coded endpoint set `A`.** `codedEndpoints R` is the set of `e^{−2iπs}` with `s` related by `R` to some `t` with a different boundary point; with `R = cadlagChordRelation Z` this is the paper's `A = {x ∈ 𝕊¹ : ∃ y ≠ x, x ≃ y}`. The geometric variant `chordEndpoints L` (endpoints of chords contained in `L`) is also defined; the two agree almost surely (D5).
- **Faces.** `faces L` is the set of connected components of the closed disk minus `L`, taken in `ℂ`. The unit circle lies in `L` almost surely, so the outer boundary adds no face. For polygon dissections the faces are the components inside the open polygon (`polygonFaces`).
- **Hausdorff and upper Minkowski dimension.** `dimH` of Mathlib: in `ℂ` for the three statements of Theorem 5.1, in `ℝ` for subsets of `[0,1]` in Proposition 5.3 and Lemma 5.4; `upperMinkowskiDim` is the infimum of the exponents `s` with `N(A, ε) ε^s → 0`, `N` the external covering number.
- **First return.** `cadlagChordRelation` is the relation `≃^Z` of Definition 2.7 (checked by `definition_2_7`); `minimalityChordRelation` is the relation `~` of Definition 2.4 for the Brownian excursion; `heightChordRelation` is `≈^{H^exc}`.

## Substantive differences

### D1 — Maximality in Definition 2.2 and Proposition 2.5

- **Paper:** a lamination is a closed union of noncrossing chords; "maximal" means maximal for inclusion among laminations; Proposition 2.5 says `L(e)` is maximal.
- **Formalization:** maximality of the chord family: the pairwise noncrossing family of chords of `L(e)` is such that every chord crossing none of them is one of them (`IsMaximalPaperFamily`). `definition_2_2` proves the equivalence of the library's lamination predicate with the paper's closed-union-of-noncrossing-chords definition.
- **Reason:** with the literal inclusion reading the parallel vertical chords, with the two endpoint singletons, are noncrossing and their union is the closed disk, a lamination that contains every lamination. The closed disk is then the only maximal lamination, and `L(e)`, which is not the disk, is not maximal, so Proposition 2.5 is false as read.
- **Classification:** error in the paper (a definition whose literal reading makes a stated proposition false); the intended meaning is that used by Aldous and Le Gall–Paulin.
- **Mathematical effect:** correction (changed formulation of maximality).
- **Paper argument checked:** the proposition is cited, not proved, in the paper.
- **Manuscript action:** corrigendum.

### D2 — The dual-tree map `φ` (Proposition 1.4 (ii), Lemma 1.9)

- **Paper:** `φ` is the rooted ordered dual tree of Figure 2; Lemma 1.9 says `D(W(φ(ω))) = ω`.
- **Formalization:** `lemma_1_9` proves that every dissection `ω` of `P_{n+1}` has a unique tree with `n` leaves and no vertex with one child whose coded dissection is `ω`, and that this tree has the outdegrees `deg f − 1` of the faces of `ω`, and `0` for the `n` leaves. `φ(ω)` is represented by this unique inverse coder: `proposition_1_4_ii` is stated for any map `φ` with these properties (which the lemma shows is unique). The Lemma 1.9 docstring says so. The agreement with the pictorial dual of Figure 2 is the paper's Lemma 1.9, not a separate Lean theorem.
- **Classification:** formalization choice.
- **Mathematical effect:** different but equivalent characterisation of `φ`.
- **Paper argument checked:** partly (the construction of Figure 2 is not formalized).
- **Manuscript action:** none.

### D3 — The Section 3.2 coupling as a hypothesis predicate

- **Paper:** Skorokhod's representation theorem is invoked to realise, on one probability space, trees `t_n` with the leaf-conditioned laws and a process `X` with law `P^exc` such that, almost surely, `(sup_t |Λ(⌊ζ_n t⌋)/(n+1) − t|, X^n) → (0, X)`.
- **Formalization:** the coupling is the predicate `IsLeafSkorokhodCoupling P μ θ q B T X` (marginals, almost sure convergence). Propositions 3.4, 3.5 and Lemmas 3.6–3.8 are proved for every coupling satisfying it, and `exists_isLeafSkorokhodCoupling` proves that such a coupling exists under (H_θ) for every admissible sequence (Theorem 3.3 and Skorokhod's representation theorem), so the hypothesis is not vacuous. The predicate has no measurability assumption on `X`; the measurability of `X` needed to push `P` forward is derived inside the proofs: the equality `Measure.map X P = levyExcLaw θ` forces `X` to be almost everywhere measurable, because `levyExcLaw θ` is not a Dirac mass (`levyExcLaw_ne_dirac`; Mathlib's `Measure.map` of a non-a.e.-measurable map is zero, and a probability measure cannot be zero; the argument uses the dense jumps for θ < 2 and a Gaussian bridge value at `1/2` for θ = 2).
- **Classification:** formalization choice.
- **Mathematical effect:** none (the statements are those of the paper under the paper's coupling; they hold for every coupling).
- **Paper argument checked:** yes (the coupling and its use).
- **Manuscript action:** none.

### D4 — Frozen hypotheses that the proofs do not use

- **Paper:** Propositions 3.4, 3.5 and Lemmas 3.7, 3.8 are stated for `B → ∞` and (H_θ); Lemma 3.6 additionally uses `q → ∞` and admissibility.
- **Formalization:** the frozen statements keep all these binders (`hBtop`, `hH`, `hq`, `hadm`, `hBpos`), but the proofs do not need `B → ∞` in Propositions 3.4, 3.5 and Lemmas 3.7, 3.8, and in Lemma 3.6 they do not need (H_θ), `q → ∞` or admissibility either: the coupling hypothesis already contains the convergence that is used. The statements hold more generally than frozen.
- **Reason:** the statements were frozen before the proofs, as the paper states them; the generalizations are not claimed as statements.
- **Classification:** formalization choice.
- **Mathematical effect:** the Lean statements are as strong as the paper's, with unused hypotheses.
- **Paper argument checked:** partly (the proofs of Lemmas 3.6–3.8 and Propositions 3.4 and 3.5 are not line-by-line translations; Lemma 3.6 is left to the reader in the paper).
- **Manuscript action:** none.

### D5 — Proof routes that differ from the paper

Most results follow from the library `random-trees-lean`, whose `BGW.Laminations` layer already treats this paper (convergence along leaf-conditioned sequences, the identity of the Lévy and height chord relations, the dimension theorems). The new arguments of this project are:

- **Coded endpoints are the geometric endpoints** (Theorem 5.1, `theorem_5_1_endpoints`, `brownian_codedEndpoints_ae`, `brownian_compacts_ae`). The library computes the dimension of the geometric endpoint set of the lamination; the paper's `A` is the coded set. A deterministic chord lemma plus the almost sure small-chord property (from (H0) and (H2)) shows that the two sets agree almost surely; at θ = 2 the coded set of the first-return relation equals that of the minimum relation, and `L(X^exc) = L(e)` almost surely.
- **Faces of dissections** (Definition 1.1): faces as components of the complement of the dissection inside the polygon correspond to the combinatorial faces with their degrees.
- **Section 1 bridges** between the paper's literal geometric formulation (sides and diagonals with labelled vertices, Ulam–Harris labels) and the library's combinatorial one, including the Łukasiewicz-path dissection `D(W(τ))` of Proposition 1.8 versus the library's tree dissection, and Propositions 1.7 (i)–(ii).
- **The non-Dirac lemma** of D3, used in Propositions 3.4, 3.5 and Lemmas 3.6–3.8.
- **Lemmas 3.9, 3.10 and Proposition 4.4** are proved from the library's geometric component results and the almost sure regularity facts.

The paper's arguments for Lemma 3.6, Proposition 3.10 and Proposition 4.4 are sketched or cite other work; the Lean proofs do not repair these sketches, they prove the statements by other means.

- **Classification:** formalization choice.
- **Paper argument checked:** partly: where the written proof is complete it is followed in outline; where it is a sketch (above), the written step is not checked.

### D6 — Errors found in the paper's proofs

All three are classified **error in the paper** (a step that does not follow, or a statement that fails as read) and are for the corrigendum. They were found by the formalization and confirmed by an independent reading of the paper for the first two. None changes a statement of the paper except the third.

1. **Proof of the converse in Theorem 4.5.** The proof says: if `s ≈^{H^exc} t` and `card cl(s) ≥ 3`, then `s = min cl(s)` and `t = max cl(s)`. This is false when `s ≈ t` holds by the first alternative of the definition (`H > H_s` on `(s, t)`): then `s < t` are consecutive points of an infinite class `cl(a)`, `a` a jump time, strictly inside `[a, b]`. A repair uses Proposition 4.1 (i), by which the class is `{u ∈ [a,b] : X_u = inf_{[a,u]} X}`: on a gap `(s, t)` of this closed set the running infimum is constant, so `X_s = X_t < X_r` for `r ∈ (s, t)` and there is no jump at `s`; this is case (ii) of Proposition 2.12, so `s ≃^X t`. The statement of Theorem 4.5 is not affected; the Lean proof follows the library's route (D5), not the written one. Also the typo `\min\card` for `\min`.
2. **Upper Minkowski step in the proof of Theorem 5.1.** The chain `1 − 1/θ ≤ dim A ≤ upper-Minkowski-dim(A) ≤ max_{(I,J)} upper-Minkowski-dim(A^{(I,J)}) ≤ 1 − 1/θ` is invalid at the third inequality: `A` is the countable union of the sets `A^{(I,J)}` over the rational pairs `(I, J)`, and the upper Minkowski dimension is not countably stable (it is for finite unions only). The Hausdorff dimension is countably stable, so the conclusion `dim A = 1 − 1/θ` is recovered by bounding `dim A` by the supremum of the `dim A^{(I,J)}` directly; whether the upper Minkowski claim for `A` itself holds was not examined. The Lean proof of `theorem_5_1_endpoints` goes through the library and uses Hausdorff dimension only.
3. **Literal maximality in Definition 2.2** (D1).

Typographical errors found (for the corrigendum, as the author decides):

- the sign of `ζ_1` in (defHexc): the printed formula has `g_1 − inf{s > 1 : X_s = I_s}`, which should be `d_1 − g_1`, as in Proposition 2.1;
- the pseudo-distance `d_g` is printed with `g(s) − g(t)`; it should be `g(s) + g(t) − 2 min`;
- `\min\card` in the proof of Theorem 4.5;
- `s_r` for `s_i` in Proposition 1.7 (ii);
- `P_n` for `P_{n+1}` in Remark 3.2 (i) (the dissections of `P_{n+1}` have `n` leaves).

Other imprecisions (the index shift in the polygon, the definition of `s^i_j` in Proposition 1.8, the exclusion `(α, β) ≠ (0, 1)` in Proposition 2.12, the unstated joint convergence in the coupling) did not require a change of statement.

## Corrections to the paper

The errors found within the reviewed scope are the three of D6 (Theorem 4.5 converse, the upper Minkowski step of Theorem 5.1, and the literal maximality of Definition 2.2), plus the typographical errors listed there. No error was recorded in a work cited by the paper. No published erratum exists.

## Verification and assumptions

- **Toolchain:** Lean 4.35.0; Mathlib v4.35.0; random-trees-lean `3fe0ebb65a83f140bcdc288df6a00d659476cba3`, unmodified.
- **Build:** `lake build --wfail StableLaminations Solution` and `lake build Challenge`, as in the README; `--wfail` makes any warning fail the build.
- **Axioms:** `#print axioms` on all 56 declarations of `StableLaminations.Statements` and `StableLaminations.StatementsAux` prints `[propext, Classical.choice, Quot.sound]` for each; the CI workflow runs this check.
- **Semantic dependencies:** the definitions listed under "Definitions and conventions"; the differences from the paper are the orientation, closures, `NonemptyCompacts`, (H_θ) as a domain-of-attraction predicate, convergence along admissible sizes, and the coded endpoint set `A`.
- **Statement preservation:** the 10 main declarations and the 46 numbered declarations were approved by the author before the proofs began and were then frozen, in `Defs.lean` and `Statements.lean` and in `DefsAux.lean` and `StatementsAux.lean`; the proofs were developed against them without change.
- **Source-fidelity review (statements):** independent agent audits of the statements against the source, by agents other than the statements' author: key statements, Sections 1, 2 and 3–5 of the numbered statements, and three blind read-backs of the main theorems. No statement was found not faithful; the departures noted by the audits are those recorded above, and the audit of the numbered statements found the maximality problem of D1 (the first draft of `proposition_2_5` was corrected before the freeze) and led to the changes to `proposition_1_4_ii`, `exists_isLeafSkorokhodCoupling` and the coded endpoint set `A`.
- **Source-fidelity review (proofs):** independent agent re-audits of sealed proofs (statement proved as frozen, no vacuity, no harmful junk value, bridges, axioms) covered Theorems 3.1 (both cases), 4.5, 5.1 (endpoints, lamination, faces) with `brownian_codedEndpoints_ae`, Section 1 (Definition 1.1, Propositions 1.4 (ii), 1.7, 1.8, Lemma 1.9), Definition 2.2, Proposition 2.5, Remark 2.6, Propositions 3.4, 3.5, Lemmas 3.6–3.9, Proposition 3.10, Propositions 4.1, 4.2, Remark 4.3 (2), Proposition 5.3 and Lemma 5.4; all passed. The proofs of `hTheta_of_finiteVariance`, `hTheta_of_tail`, `brownian_compacts_ae`, Propositions 2.1, 2.9, 2.10, 2.12, 2.14, 2.15, Definitions 1.2, 1.3, 1.6, 2.4, 2.7, 2.11, 2.13, Remarks 2.8, 3.2, 4.3 (1), Theorem 3.3 and Proposition 4.4 had no separate re-audit beyond the check that the statement is proved as frozen with the standard axioms.
- **Comparator:** `Challenge.lean` restates, importing only Mathlib, Theorem 3.1 (both cases), Theorem 4.5 and Theorem 5.1 (endpoints, lamination, faces) with every definition they reach; `comparator.json` selects 68 theorem names (the six targets, the pin `dist_eq_j1Dist`, four guarantees behind the laws of Theorem 4.5, and 57 well-definedness facts used inside definitions) and one definition name, the metric structure `BGW.Skorokhod.instMetricSpace` on the Skorokhod space, a deliberate definition hole whose distance is pinned to the J1 distance by the compared theorem `dist_eq_j1Dist`. A local run of the Comparator procedure (`scripts/local_compare.py`) reports that statements and reachable constants match and that only `propext`, `Classical.choice` and `Quot.sound` occur; the other numbered results are proved in the repository and mapped in the coverage table. Every selected name has its own declaration line in the Challenge. The four guarantees are library theorems compared as stated: `BGW.StableTrees.isProbabilityMeasure_unitExcursionMeasure` (so `unitExcursionLaw θ` is the normalized excursion measure, not the fallback Dirac mass of `toProbOrJunk`), `isUniversalHeightSeq_heightEps` (the occupation-time approximations converge along the cutoff sequence used by `heightUniv`, at rational times and almost every time), `ae_exists_isExcursionHeightVersion_unit` (almost surely the height process of the excursion has a continuous version, which `excursionHeight` then selects) and `measurable_excursionPair` (so `excLaw` is a genuine image measure).
- **Kernel replay:** the exported solution was replayed by `leanchecker` and by the independent checker NanoDa, both without error (local run). The official Palomar full mechanical preflight passed on release v1.0.1 (commit `3a44045`): Comparator, Lean's kernel, con-ron and NanoDa accepted the solution.

Building and kernel checking show that the Lean statements are proved from the listed axioms; they do not show that the statements say what the paper says.

## How the formalization was produced

The author made the decisions: the scope (every numbered statement), the approval of the statements, the acceptance of the corrected maximality statement and of the coded endpoint set, the release layout and the dependency. The formalization was produced with AI assistance: statements were drafted by agents, audited by other agents and read back blind; proofs were written by AI agents, with the hardest steps (Definition 1.1 faces, Section 3 convergence, Theorem 5.1 endpoints, the θ = 2 identifications) needing several attempts; re-audits were assigned to agents other than the proof's author. The Lean kernel checks the proofs; no human line-by-line review of the proofs is claimed.

A different Lean proof does not repair a gap in the manuscript: the gaps of D6 are recorded for a corrigendum.

## Unresolved coverage or correspondence obligations

- No result in scope is unproved.
- Not done: the Palomar submission.
- Not examined: whether the upper Minkowski dimension of `A` (as opposed to its Hausdorff dimension) equals `1 − 1/θ`.
