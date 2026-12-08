module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Definition1_1Dissection
public import StableLaminations.Proofs.Numbered.Definition1_1Faces
public import StableLaminations.Proofs.Numbered.Definition1_2
public import StableLaminations.Proofs.Numbered.Definition1_3
public import StableLaminations.Proofs.Numbered.Proposition1_4I
public import StableLaminations.Proofs.Numbered.Definition1_6
public import StableLaminations.Proofs.Numbered.Proposition1_7I
public import StableLaminations.Proofs.Numbered.Proposition1_7Ii
public import StableLaminations.Proofs.Numbered.Proposition1_8
public import StableLaminations.Proofs.Numbered.Proposition1_4Ii
public import StableLaminations.Proofs.Numbered.Lemma1_9
public import StableLaminations.Proofs.Numbered.Proposition2_1
public import StableLaminations.Proofs.Numbered.Definition2_2
public import StableLaminations.Proofs.Numbered.Definition2_4
public import StableLaminations.Proofs.Numbered.Proposition2_5
public import StableLaminations.Proofs.Numbered.Remark2_6
public import StableLaminations.Proofs.Numbered.Definition2_7
public import StableLaminations.Proofs.Numbered.Remark2_8
public import StableLaminations.Proofs.Numbered.Proposition2_9
public import StableLaminations.Proofs.Numbered.Proposition2_10
public import StableLaminations.Proofs.Numbered.Definition2_11
public import StableLaminations.Proofs.Numbered.Proposition2_12
public import StableLaminations.Proofs.Numbered.Definition2_13
public import StableLaminations.Proofs.Numbered.Proposition2_14
public import StableLaminations.Proofs.Numbered.Proposition2_15
public import StableLaminations.Proofs.Numbered.Remark3_2I
public import StableLaminations.Proofs.Numbered.Remark3_2ILimit
public import StableLaminations.Proofs.Numbered.Remark3_2Ii
public import StableLaminations.Proofs.Numbered.Remark3_2IiLimit
public import StableLaminations.Proofs.Numbered.Theorem3_3I
public import StableLaminations.Proofs.Numbered.Theorem3_3Ii
public import StableLaminations.Proofs.Numbered.ExistsIsLeafSkorokhodCoupling
public import StableLaminations.Proofs.Numbered.Proposition3_4
public import StableLaminations.Proofs.Numbered.Proposition3_5
public import StableLaminations.Proofs.Numbered.Lemma3_6
public import StableLaminations.Proofs.Numbered.Lemma3_7
public import StableLaminations.Proofs.Numbered.Lemma3_8
public import StableLaminations.Proofs.Numbered.Lemma3_9
public import StableLaminations.Proofs.Numbered.Proposition3_10
public import StableLaminations.Proofs.Numbered.Proposition4_1
public import StableLaminations.Proofs.Numbered.Proposition4_2
public import StableLaminations.Proofs.Numbered.Remark4_3I
public import StableLaminations.Proofs.Numbered.Remark4_3Ii
public import StableLaminations.Proofs.Numbered.Proposition4_4
public import StableLaminations.Proofs.Numbered.Proposition5_3
public import StableLaminations.Proofs.Numbered.Lemma5_4

/-!
# Statements of the numbered results of *Random stable laminations of the disk*

The definitions, lemmas, propositions, theorems and remarks of Kortchemski, *Random stable
laminations of the disk*, other than the main theorems (`StableLaminations.Statements`), stated
with the definitions of `StableLaminations.Defs`, `StableLaminations.DefsAux` and of the
random-trees library (`bgw`). Remarks 1.5, 2.3, 3.2 (iii) and 5.2 make no mathematical claim;
Remark 4.6 restates Proposition 1.7 and Theorem 4.5.

The statements are frozen: each proof refers to the declarations of the matching module
`StableLaminations.Proofs.Numbered.*`, where the proof is developed.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations

/-- **Definition 1.1** (dissections). The geometric realisation of the combinatorial dissections
`PolygonDissection n` is a bijection onto the dissections of the polygon `P_{n+1}`. -/
theorem definition_1_1_dissection {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun Dn : PolygonDissection n => toPlane (polygonDissectionCompact Dn)) ∧
      Set.range (fun Dn : PolygonDissection n => toPlane (polygonDissectionCompact Dn)) =
        {K | IsPolygonDissection (n + 1) K} := by
  exact Proofs.Numbered.Definition1_1Dissection.main hn

/-- **Definition 1.1** (faces and degrees). The faces of `Dn` (next-dart orbits) correspond
bijectively to the connected components of the complement of the dissection inside the polygon,
and `faceDegree` is the number of sides surrounding the face. -/
theorem definition_1_1_faces {n : ℕ} (hn : 2 ≤ n) (Dn : PolygonDissection n) :
    ∃ φ : Finset (Dart n) → Set ℂ,
      Set.BijOn φ (BGW.Combinatorics.Dissection.faces Dn : Set (Finset (Dart n)))
          (polygonFaces (n + 1) (toPlane (polygonDissectionCompact Dn))) ∧
        ∀ F ∈ BGW.Combinatorics.Dissection.faces Dn,
          faceDegree F = polygonFaceDegree (n + 1) (toPlane (polygonDissectionCompact Dn)) (φ F) := by
  exact Proofs.Numbered.Definition1_1Faces.main hn Dn

/-- **Definition 1.2.** Plane trees are the paper's trees: `t ↦ ulamTree t` is a bijection onto the
trees of Definition 1.2, the offspring field of `t.toLocallyFinite` is `k_u(τ)`, `size` is
`ζ(τ) = Card τ`, `degreeCount 0` is the number `λ(τ)` of leaves, and the shift
`T_u τ = {v | uv ∈ τ}` at every vertex `u` is a tree. -/
theorem definition_1_2 :
    Set.BijOn ulamTree Set.univ {τ | IsUlamTree τ} ∧
      ∀ t : PlaneTree,
        (∀ u ∈ ulamTree t, ∀ j : ℕ, u ++ [j] ∈ ulamTree t ↔ 1 ≤ j ∧ j ≤ t.toLocallyFinite.val u) ∧
          t.size = (ulamTree t).ncard ∧
          t.degreeCount 0 = {u ∈ ulamTree t | t.toLocallyFinite.val u = 0}.ncard ∧
          ∀ u ∈ ulamTree t, IsUlamTree {v | u ++ v ∈ ulamTree t} := by
  exact Proofs.Numbered.Definition1_2.main

/-- **Definition 1.3.** For an offspring law `ρ` with mean at most `1` and `ρ(1) < 1`, the law
`bienaymeLaw ρ` is carried by finite trees, has the branching property (1)–(2) of the definition
(`IsBienayme`: the root has `j` children with probability `ρ(j)`, and given this the `j` subtrees
are independent with the same law), and is the unique such probability measure. -/
theorem definition_1_3 (ρ : PMF ℕ) (hmean : ∑' j : ℕ, (j : ℝ≥0∞) * ρ j ≤ 1) (h1 : ρ 1 < 1) :
    LocallyFinite.IsBienayme (LocallyFinite.bienaymeLaw ρ.toMeasure) ρ.toMeasure ∧
      LocallyFinite.bienaymeLaw ρ.toMeasure (Set.range PlaneTree.toLocallyFinite)ᶜ = 0 ∧
      ∀ P : Measure LocallyFinite.Tree, IsProbabilityMeasure P →
        P (Set.range PlaneTree.toLocallyFinite)ᶜ = 0 → LocallyFinite.IsBienayme P ρ.toMeasure →
          P = LocallyFinite.bienaymeLaw ρ.toMeasure := by
  exact Proofs.Numbered.Definition1_3.main ρ hmean h1

/-- **Proposition 1.4** (first part). For a critical `μ` with `μ 1 = 0` and `n ≥ 2`:
`Z_n > 0` iff `P_μ[λ(τ) = n] > 0`. -/
theorem proposition_1_4_i {μ : PMF ℕ} (hc : IsCritical μ) (hμ1 : μ 1 = 0) {n : ℕ} (hn : 2 ≤ n) :
    0 < dissectionNormalizer μ n ↔
      0 < LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.leafCountEvent n) := by
  exact Proofs.Numbered.Proposition1_4I.main hc hμ1 hn

/-- **Definition 1.6.** `t.vertices`, read as Ulam–Harris labels, lists the vertices
`u(0) < ⋯ < u(ζ-1)` of `t` in lexicographic order; `height` is `H_n = |u(n)|`; and the
Łukasiewicz path satisfies `W_0 = 0`, `W_{n+1} = W_n + k_{u(n)} - 1`. -/
theorem definition_1_6 (t : PlaneTree) :
    t.vertices.length = t.size ∧
      (∀ u, u ∈ t.vertices.map paperLabel ↔ u ∈ ulamTree t) ∧
      (t.vertices.map paperLabel).Pairwise (List.Lex (· < ·)) ∧
      (∀ i (hi : i < t.size) u, t.vertices[i]? = some u → t.height ⟨i, hi⟩ = u.length) ∧
      t.lukasiewicz 0 = 0 ∧
      ∀ i u, i < t.size → t.vertices[i]? = some u →
        t.lukasiewicz (i + 1) = t.lukasiewicz i + (t.toLocallyFinite.val (paperLabel u) : ℤ) - 1 := by
  exact Proofs.Numbered.Definition1_6.main t

/-- **Proposition 1.7 (i).** If `u(n)` has `k > 0` children and
`s_i = inf {l ≥ n+1 : W_l = W_{n+1} - (i-1)}`, then `u(s_i)` is the `i`-th child of `u(n)`. -/
theorem proposition_1_7_i (t : PlaneTree) {n : ℕ} {u : List ℕ} (hu : t.vertices[n]? = some u)
    (hk : 0 < t.toLocallyFinite.val (paperLabel u)) {i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ t.toLocallyFinite.val (paperLabel u)) :
    t.vertices[sInf {l : ℕ | n + 1 ≤ l ∧
        t.lukasiewicz l = t.lukasiewicz (n + 1) - ((i : ℤ) - 1)}]? = some (u ++ [i - 1]) := by
  exact Proofs.Numbered.Proposition1_7I.main t hu hk hi hik

/-- **Proposition 1.7 (ii).** With `s_i` as in (i): `H_{s_1} = ⋯ = H_{s_k} = H_n + 1`, and
`H_j > H_{s_i}` for `j ∈ (s_i, s_{i+1})`, `1 ≤ i ≤ k-1`. -/
theorem proposition_1_7_ii (t : PlaneTree) {n : ℕ} (hn : n < t.size) {u : List ℕ}
    (hu : t.vertices[n]? = some u) (hk : 0 < t.toLocallyFinite.val (paperLabel u)) :
    let k := t.toLocallyFinite.val (paperLabel u)
    let s : ℕ → ℕ := fun i =>
      sInf {l : ℕ | n + 1 ≤ l ∧ t.lukasiewicz l = t.lukasiewicz (n + 1) - ((i : ℤ) - 1)}
    (∀ i, 1 ≤ i → i ≤ k → ∃ hs : s i < t.size, t.height ⟨s i, hs⟩ = t.height ⟨n, hn⟩ + 1) ∧
      ∀ i, 1 ≤ i → i + 1 ≤ k → ∀ j (hj : j < t.size), s i < j → j < s (i + 1) →
        ∀ hs : s i < t.size, t.height ⟨s i, hs⟩ < t.height ⟨j, hj⟩ := by
  exact Proofs.Numbered.Proposition1_7Ii.main t hn hu hk

/-- **Proposition 1.8.** For an integer path `Z_0 = 0, …, Z_ζ = -1` (`ζ ≥ 2`), nonnegative before
`ζ`, with increments in `{-1, 1, 2, …}`, the set `D(Z)` is a dissection of `P_{Λ(ζ)+1}`. -/
theorem proposition_1_8 (Z : ℕ → ℤ) (ζ : ℕ) (hζ : 2 ≤ ζ) (h0 : Z 0 = 0) (hend : Z ζ = -1)
    (hnonneg : ∀ k < ζ, 0 ≤ Z k) (hstep : ∀ i < ζ, Z (i + 1) - Z i = -1 ∨ 1 ≤ Z (i + 1) - Z i) :
    IsPolygonDissection (pathLeafCount Z ζ + 1) (pathDissection Z ζ) := by
  exact Proofs.Numbered.Proposition1_8.main Z ζ hζ h0 hend hnonneg hstep

/-- **Proposition 1.4** (second part). If `ℓ_n` has law `P^μ_n`, its dual tree `φ(ℓ_n)` has law
`P_μ[· | λ(τ) = n]`. The dual tree map `φ` is any map with the property of Lemma 1.9: `φ(ω)` has
`n` leaves, no vertex with one child, and `D(W(φ(ω))) = ω`; by Lemma 1.9 this determines `φ`. -/
theorem proposition_1_4_ii {μ : PMF ℕ} (hc : IsCritical μ) (hμ1 : μ 1 = 0) {n : ℕ}
    (hn : 2 ≤ n) (h : 0 < dissectionNormalizer μ n)
    (φ : PolygonDissection n → PlaneTree)
    (hφ : ∀ Dn, (φ Dn).degreeCount 1 = 0 ∧ (φ Dn).degreeCount 0 = n ∧
      lukasiewiczDissection (φ Dn) = toPlane (polygonDissectionCompact Dn)) :
    ((dissectionPMF μ n h).map fun Dn => (φ Dn).toLocallyFinite).toMeasure =
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw μ.toMeasure)
        (LocallyFinite.leafCountEvent n) := by
  exact Proofs.Numbered.Proposition1_4Ii.main hc hμ1 hn h φ hφ

/-- **Lemma 1.9.** For every dissection `ω` of `P_{n+1}` (`n ≥ 2`) there is a unique tree `τ` with
`n` leaves and no vertex with one child such that `D(W(τ)) = ω`, and this tree is a dual tree of
`ω`: its outdegrees are the numbers `deg f - 1` over the faces `f` of `ω`, and `0` for its `n`
leaves. We represent `φ(ω)` by this unique inverse coder; its agreement with the rooted ordered dual
of Figure 2 is the paper's Lemma 1.9, not a separate Lean theorem here. -/
theorem lemma_1_9 {n : ℕ} (hn : 2 ≤ n) (Dn : PolygonDissection n) :
    (∃! t : PlaneTree, t.degreeCount 1 = 0 ∧ t.degreeCount 0 = n ∧
        lukasiewiczDissection t = toPlane (polygonDissectionCompact Dn)) ∧
      ∀ t : PlaneTree, t.degreeCount 1 = 0 → t.degreeCount 0 = n →
        lukasiewiczDissection t = toPlane (polygonDissectionCompact Dn) →
          (t.degrees : Multiset ℕ) =
            (BGW.Combinatorics.Dissection.faces Dn).1.map (fun F => faceDegree F - 1) +
              Multiset.replicate n 0 := by
  exact Proofs.Numbered.Lemma1_9.main hn Dn

/-- **Proposition 2.1** (Chaumont). For the `θ`-stable process `X`, with
`g_1 = sup {s ≤ 1 : X_s = I_s}`, `d_1 = inf {s > 1 : X_s = I_s}` and `ζ_1 = d_1 - g_1`, the process
`X*_s = ζ_1^{-1/θ} (X_{g_1 + ζ_1 s} - X_{g_1})`, `s ∈ [0,1]`, is a.s. the normalised straddling
excursion of the library, and its law is `P^exc`. -/
theorem proposition_2_1 {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    (∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      let g₁ : ℝ≥0 := sSup {s : ℝ≥0 | s ≤ 1 ∧ f.1 s = runningInfLoc f s}
      let d₁ : ℝ≥0 := sInf {s : ℝ≥0 | 1 < s ∧ f.1 s = runningInfLoc f s}
      ∀ s : unitInterval,
        (excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f)) : D 1 ℝ) s =
          ((d₁ : ℝ) - g₁) ^ (-1 / θ) * (f.1 (g₁ + (d₁ - g₁) * ⟨(s : ℝ), s.2.1⟩) - f.1 g₁)) ∧
      Measure.map (fun f => (excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f)) :
          D 1 ℝ)) (stableLocalLaw θ : Measure DLoc) = (levyExcLaw θ : Measure (D 1 ℝ)) := by
  exact Proofs.Numbered.Proposition2_1.main hθ

/-- **Definition 2.2** (geodesic lamination). The library predicate `IsGeodesicLamination` is the
paper's: a closed subset of the closed disk which is a union of noncrossing chords (two chords
either coincide or meet only at common endpoints). -/
theorem definition_2_2 (K : NonemptyCompacts ClosedDisk) :
    IsGeodesicLamination K ↔
      ∃ C : Set (ℂ × ℂ), (∀ c ∈ C, ‖c.1‖ = 1 ∧ ‖c.2‖ = 1) ∧
        (∀ c ∈ C, ∀ c' ∈ C, segment ℝ c.1 c.2 ≠ segment ℝ c'.1 c'.2 →
          segment ℝ c.1 c.2 ∩ segment ℝ c'.1 c'.2 ⊆ ({c.1, c.2} : Set ℂ) ∩ {c'.1, c'.2}) ∧
        toPlane K = ⋃ c ∈ C, segment ℝ c.1 c.2 := by
  exact Proofs.Numbered.Definition2_2.main K

/-- **Definition 2.4.** Almost surely the excursion `e = X^exc` at `θ = 2` has a continuous version,
and the relation `s ~ t` (`e(s) = e(t) = min_[s ∧ t, s ∨ t] e`) is its minimum relation. -/
theorem definition_2_4 :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      ∃ e : C(unitInterval, ℝ), (∀ s, e s = Z s) ∧
        minimalityChordRelation Z = continuousChordRelation e := by
  exact Proofs.Numbered.Definition2_4.main

/-- **Proposition 2.5** (Aldous; Le Gall–Paulin). Almost surely, `L(e)`, the union of the chords
`[e^{-2iπs}, e^{-2iπt}]` over `s ~ t`, is closed (it is the compact `brownianLamination`), is a
geodesic lamination, and is maximal: every chord that crosses none of its chords is one of them.
Maximality is stated for the family of chords, the meaning used by Aldous and Le Gall–Paulin; the
literal reading of Definition 2.2 (maximal for inclusion among closed unions of noncrossing
chords) would make the closed disk, a union of parallel chords, the only maximal lamination. -/
theorem proposition_2_5 :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      toPlane (brownianLamination Z) = chordUnion (minimalityChordRelation Z) ∧
        IsGeodesicLamination (brownianLamination Z) ∧
        IsMaximalPaperFamily (minimalityChordRelation Z) := by
  exact Proofs.Numbered.Proposition2_5.main

/-- **Remark 2.6.** Almost surely, the unit circle is contained in `L(e)`, and every face of `L(e)`
is an open triangle whose vertices lie on the unit circle. -/
theorem remark_2_6 :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      Metric.sphere (0 : ℂ) 1 ⊆ chordUnion (minimalityChordRelation Z) ∧
        ∀ V ∈ faces (chordUnion (minimalityChordRelation Z)),
          ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
            V = interior (convexHull ℝ {a, b, c}) := by
  exact Proofs.Numbered.Remark2_6.main

/-- **Definition 2.7.** For `Z` with `Z_0 = 0`, `cadlagChordRelation Z` is the relation `≃^Z`:
for `s < t`, `s ≃ t` iff `t = inf {u > s : Z_u ≤ Z_{s-}}` (with `Z_{0-} = 0`), extended
symmetrically, and `s ≃ s`. -/
theorem definition_2_7 (Z : D 1 ℝ) (hZ0 : Z 0 = 0) :
    let Zm : unitInterval → ℝ := fun s => if s = 0 then 0 else Function.leftLim Z s
    let R : unitInterval → unitInterval → Prop := fun s t =>
      s < t ∧ (∃ u : unitInterval, s < u ∧ Z u ≤ Zm s) ∧
        t = sInf {u : unitInterval | s < u ∧ Z u ≤ Zm s}
    cadlagChordRelation Z = {p | p.1 = p.2 ∨ R p.1 p.2 ∨ R p.2 p.1} := by
  exact Proofs.Numbered.Definition2_7.main Z hZ0

/-- **Remark 2.8.** If `s ≃^Z t` and `s < t`, then `Z_{s-} = Z_t` and `Z_r > Z_{s-}` for
`r ∈ (s,t)`. -/
theorem remark_2_8 (Z : D 1 ℝ) (hZ : IsCodingPath Z) {s t : unitInterval}
    (hst : (s, t) ∈ cadlagChordRelation Z) (hlt : s < t) :
    Z t = Function.leftLim Z s ∧ ∀ r ∈ Set.Ioo s t, Function.leftLim Z s < Z r := by
  exact Proofs.Numbered.Remark2_8.main Z hZ hst hlt

/-- **Proposition 2.9.** Under the standing assumptions and (H1)–(H4), `L(Z)`, the union of the
chords `[e^{-2iπs}, e^{-2iπt}]` over `s ≃^Z t`, is closed (it is the compact `cadlagCompacts Z`), is
a geodesic lamination, and contains the unit circle. -/
theorem proposition_2_9 (Z : D 1 ℝ) (hZ : IsCodingPath Z) (h1 : DistinctIntervalMinima Z)
    (h2 : DropsAfterPositiveJump Z) (h3 : DropsBeforePositiveJump Z)
    (h4 : JumpsBeforeLocalMinimum Z) :
    toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) ∧
      IsGeodesicLamination (cadlagCompacts Z) ∧
      Metric.sphere (0 : ℂ) 1 ⊆ chordUnion (cadlagChordRelation Z) := by
  exact Proofs.Numbered.Proposition2_9.main Z hZ h1 h2 h3 h4

/-- **Proposition 2.10.** For `1 < θ < 2`, almost surely `X^exc` satisfies (H0)–(H4). -/
theorem proposition_2_10 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      DenseJumpTimes Z ∧ DistinctIntervalMinima Z ∧ DropsAfterPositiveJump Z ∧
        DropsBeforePositiveJump Z ∧ JumpsBeforeLocalMinimum Z := by
  exact Proofs.Numbered.Proposition2_10.main hθ

/-- **Definition 2.11** (the `θ`-stable lamination). For `1 < θ < 2`, almost surely
`L(X^exc) = ⋃_{s ≃ t} [e^{-2iπs}, e^{-2iπt}]` is the compact `cadlagCompacts X^exc`, a geodesic
lamination; its law is `(levyExcLaw θ).map cadlagCompacts`. -/
theorem definition_2_11 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) ∧
        IsGeodesicLamination (cadlagCompacts Z) := by
  exact Proofs.Numbered.Definition2_11.main hθ

/-- **Proposition 2.12.** Almost surely, for `0 ≤ α < β ≤ 1` with `(α, β) ≠ (0, 1)`: `α ≃ β` iff
exactly one of (i) `ΔX_α > 0` and `β = inf {u ≥ α : X_u = X_{α-}}`; (ii) `ΔX_α = 0`,
`X_α = X_β` and `X_r > X_α` for `r ∈ (α, β)`. -/
theorem proposition_2_12 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ α β : unitInterval, α < β → (α, β) ≠ (0, 1) →
      ((α, β) ∈ cadlagChordRelation Z ↔
        Xor (0 < pathJump Z α ∧
              β = sInf {u : unitInterval | α ≤ u ∧ Z u = Function.leftLim Z α})
          (pathJump Z α = 0 ∧ Z α = Z β ∧ ∀ r ∈ Set.Ioo α β, Z α < Z r)) := by
  exact Proofs.Numbered.Proposition2_12.main hθ

/-- **Definition 2.13.** Under the standing assumptions, the library relation
`jumpCadlagChordRelation Z` is `E_1`, symmetrised, with the diagonal adjoined. -/
theorem definition_2_13 (Z : D 1 ℝ) (hZ : IsCodingPath Z) :
    jumpCadlagChordRelation Z =
      {p | p.1 = p.2} ∪ jumpReturnPairs Z ∪ Prod.swap ⁻¹' jumpReturnPairs Z := by
  exact Proofs.Numbered.Definition2_13.main Z hZ

/-- **Proposition 2.14.** Almost surely, for every `s < t` with `X_s = X_t` and `X_r > X_s` on
`(s,t)`, and every `ε ∈ (0, (t-s)/2)`, there are `s' ∈ [s, s+ε]` and `t' ∈ [t-ε, t]` with
`ΔX_{s'} > 0` and `t' = inf {u ≥ s' : X_u = X_{s'-}}`. -/
theorem proposition_2_14 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ s t : unitInterval, s < t → Z s = Z t →
      (∀ r ∈ Set.Ioo s t, Z s < Z r) → ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - s) / 2 →
        ∃ s' t' : unitInterval, (s : ℝ) ≤ s' ∧ (s' : ℝ) ≤ s + ε ∧ (t : ℝ) - ε ≤ t' ∧ t' ≤ t ∧
          0 < pathJump Z s' ∧
          t' = sInf {u : unitInterval | s' ≤ u ∧ Z u = Function.leftLim Z s'} := by
  exact Proofs.Numbered.Proposition2_14.main hθ

/-- **Proposition 2.15.** Almost surely, `L(X^exc)` is the closure of the union of the chords
`[e^{-2iπs}, e^{-2iπt}]` over `(s, t) ∈ E_1`. -/
theorem proposition_2_15 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      chordUnion (cadlagChordRelation Z) = closure (chordUnion (jumpReturnPairs Z)) := by
  exact Proofs.Numbered.Proposition2_15.main hθ

/-- **Remark 3.2 (i)**, uniform triangulations: for `μ_0 = μ_2 = 1/2`, `P^μ_n` is the uniform law
on the triangulations of `P_{n+1}` (dissections all of whose faces have degree `3`). -/
theorem remark_3_2_i (μ : PMF ℕ) (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < dissectionNormalizer μ n) (Dn : PolygonDissection n) :
    letI : DecidablePred fun E : PolygonDissection n =>
        ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3 := Classical.decPred _
    dissectionPMF μ n h Dn =
      if ∀ F ∈ BGW.Combinatorics.Dissection.faces Dn, faceDegree F = 3 then
        ((Finset.univ.filter fun E : PolygonDissection n =>
          ∀ F ∈ BGW.Combinatorics.Dissection.faces E, faceDegree F = 3).card : ℝ≥0∞)⁻¹
      else 0 := by
  exact Proofs.Numbered.Remark3_2I.main μ h0 h2 hn h Dn

/-- **Remark 3.2 (i)**, Aldous' theorem: for `μ_0 = μ_2 = 1/2`, Theorem 3.1 applies, so uniform
triangulations of `P_{n+1}` converge in distribution to `L(e)`. -/
theorem remark_3_2_i_limit (μ : PMF ℕ) (h0 : μ 0 = 1 / 2) (h2 : μ 2 = 1 / 2) :
    ∃ hZ : ∀ k, 0 < dissectionNormalizer μ (k + 2),
      Tendsto (fun k => boltzmannDissectionLaw μ (k + 2) (hZ k)) atTop
        (𝓝 ((levyExcLaw 2).map brownianLamination)) := by
  exact Proofs.Numbered.Remark3_2ILimit.main μ h0 h2

/-- **Remark 3.2 (ii)**, uniform dissections: for `μ_0 = 2 - √2`, `μ_1 = 0` and
`μ_i = ((2 - √2)/2)^{i-1}` (`i ≥ 2`), `P^μ_n` is the uniform law on the dissections of `P_{n+1}`. -/
theorem remark_3_2_ii (μ : PMF ℕ) (h0 : μ 0 = ENNReal.ofReal (2 - Real.sqrt 2)) (h1 : μ 1 = 0)
    (hi : ∀ i, 2 ≤ i → μ i = ENNReal.ofReal (((2 - Real.sqrt 2) / 2) ^ (i - 1))) {n : ℕ}
    (hn : 2 ≤ n) (h : 0 < dissectionNormalizer μ n) :
    dissectionPMF μ n h = uniformDissectionPMF n := by
  exact Proofs.Numbered.Remark3_2Ii.main μ h0 h1 hi hn h

/-- **Remark 3.2 (ii)**, limit: for the law `μ` of (ii), Theorem 3.1 applies, so uniform dissections
of `P_{n+1}` converge in distribution to `L(e)`. -/
theorem remark_3_2_ii_limit (μ : PMF ℕ) (h0 : μ 0 = ENNReal.ofReal (2 - Real.sqrt 2))
    (h1 : μ 1 = 0) (hi : ∀ i, 2 ≤ i → μ i = ENNReal.ofReal (((2 - Real.sqrt 2) / 2) ^ (i - 1))) :
    ∃ hZ : ∀ k, 0 < dissectionNormalizer μ (k + 2),
      Tendsto (fun k => boltzmannDissectionLaw μ (k + 2) (hZ k)) atTop
        (𝓝 ((levyExcLaw 2).map brownianLamination)) := by
  exact Proofs.Numbered.Remark3_2IiLimit.main μ h0 h1 hi

/-- **Theorem 3.3 (i)** ([K]). Under `(H_θ)`, if `t_n` has law `P_μ[· | λ(τ) = n]`, then
`sup_t |Λ_{t_n}(⌊ζ(t_n) t⌋)/n - t| → 0` in probability, along admissible `n → ∞`. -/
theorem theorem_3_3_i {μ : PMF ℕ} {θ : ℝ} (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree)
        {τ | ε < leafClockDeviation (toPlaneTree τ) (q k)}) atTop (𝓝 0) := by
  exact Proofs.Numbered.Theorem3_3I.main hH hq hadm hε

/-- **Theorem 3.3 (ii)** ([K]). Under `(H_θ)` there are positive constants `B_k → ∞` such that
`(W_{⌊ζ(t_n) t⌋}(t_n) / B_{ζ(t_n)})_{0 ≤ t ≤ 1}` converges in distribution to `X^exc`, along
admissible `n → ∞`. -/
theorem theorem_3_3_ii {μ : PMF ℕ} {θ : ℝ} (hH : HTheta μ θ) :
    ∃ B : ℕ → ℝ, (∀ k, 0 < B k) ∧ Tendsto B atTop atTop ∧
      ∀ q : ℕ → ℕ, Tendsto q atTop atTop → (∀ k, LeafAdmissible μ (q k)) →
        Tendsto (fun k => (leafTreeLaw μ (q k)).map
            fun τ => stepPath (toPlaneTree τ).increments (B (toPlaneTree τ).size))
          atTop (𝓝 (levyExcLaw θ)) := by
  exact Proofs.Numbered.Theorem3_3Ii.main hH

/-- The leaf-conditioned Skorokhod coupling of Section 3.2 exists: under `(H_θ)` there is a
norming sequence `B` such that, along every admissible sequence of leaf counts tending to
infinity, a coupling as in `IsLeafSkorokhodCoupling` can be built (Theorem 3.3 and Skorokhod's
representation theorem). -/
theorem exists_isLeafSkorokhodCoupling {μ : PMF ℕ} {θ : ℝ} (hH : HTheta μ θ) :
    ∃ B : ℕ → ℝ, (∀ k, 0 < B k) ∧ Tendsto B atTop atTop ∧
      ∀ q : ℕ → ℕ, Tendsto q atTop atTop → (∀ k, LeafAdmissible μ (q k)) →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (T : ℕ → Ω → PlaneTree) (X : Ω → D 1 ℝ), IsLeafSkorokhodCoupling P μ θ q B T X := by
  exact Proofs.Numbered.ExistsIsLeafSkorokhodCoupling.main hH

/-- **Proposition 3.4** (`θ = 2`). Under the coupling of Section 3.2, almost surely
`D(W^n) → L(e)` for the Hausdorff distance. -/
theorem proposition_3_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} (hH : HTheta μ 2) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ} (hBpos : ∀ k, 0 < B k)
    (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree} {X : Ω → D 1 ℝ}
    (hc : IsLeafSkorokhodCoupling P μ 2 q B T X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Metric.hausdorffDist (lukasiewiczDissection (T n ω))
      (chordUnion (minimalityChordRelation (X ω)))) atTop (𝓝 0) := by
  exact Proofs.Numbered.Proposition3_4.main hH hq hadm hBpos hBtop hc

/-- **Proposition 3.5** (`1 < θ < 2`). Under the coupling of Section 3.2, almost surely
`D(W^n) → L(X^exc)` for the Hausdorff distance. -/
theorem proposition_3_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ}
    (hBpos : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree}
    {X : Ω → D 1 ℝ} (hc : IsLeafSkorokhodCoupling P μ θ q B T X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Metric.hausdorffDist (lukasiewiczDissection (T n ω))
      (chordUnion (cadlagChordRelation (X ω)))) atTop (𝓝 0) := by
  exact Proofs.Numbered.Proposition3_5.main hθ hH hq hadm hBpos hBtop hc

/-- **Lemma 3.6.** Under the coupling of Section 3.2 (`1 < θ < 2`), almost surely: for every jump
time `s` of `X^exc`, with `t = inf {u > s : X^exc_u = X^exc_{s-}}`, for every small enough
`ε ∈ (0, (t-s)/2)` there is `n_0` such that for `n ≥ n_0` some `s_n ∈ (s-ε, s+ε) ∩ ζ_n^{-1} ℕ`
satisfies `inf_{[t-ε, t+ε]} X^n < X^n_{s_n-} < inf_{[s_n, t-ε]} X^n`. -/
theorem lemma_3_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ}
    (hBpos : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree}
    {X : Ω → D 1 ℝ} (hc : IsLeafSkorokhodCoupling P μ θ q B T X) :
    ∀ᵐ ω ∂P, ∀ s : unitInterval, 0 < pathJump (X ω) s →
      let t : unitInterval := sInf {u : unitInterval | s < u ∧ X ω u = Function.leftLim (X ω) s}
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε < ((t : ℝ) - s) / 2 →
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          let Xn := stepPath (T n ω).increments (B (T n ω).size)
          ∃ sn : unitInterval, (s : ℝ) - ε < sn ∧ (sn : ℝ) < s + ε ∧
            (∃ m : ℕ, (sn : ℝ) = m / (T n ω).size) ∧
            cadlagWindowInf Xn (t - ε) (t + ε) < Function.leftLim Xn sn ∧
            Function.leftLim Xn sn < cadlagWindowInf Xn sn (t - ε) := by
  exact Proofs.Numbered.Lemma3_6.main hθ hH hq hadm hBpos hBtop hc

/-- **Lemma 3.7.** Under the coupling of Section 3.2 (`1 < θ < 2`), almost surely: if `K` is the
Hausdorff limit of a subsequence `D(W^{n_k})`, then `L(X^exc) ⊆ K`. -/
theorem lemma_3_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ}
    (hBpos : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree}
    {X : Ω → D 1 ℝ} (hc : IsLeafSkorokhodCoupling P μ θ q B T X) :
    ∀ᵐ ω ∂P, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ K : Set ℂ, K.Nonempty → IsCompact K →
      K ⊆ Metric.closedBall 0 1 →
      Tendsto (fun k => Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω)) K) atTop (𝓝 0) →
        chordUnion (cadlagChordRelation (X ω)) ⊆ K := by
  exact Proofs.Numbered.Lemma3_7.main hθ hH hq hadm hBpos hBtop hc

/-- **Lemma 3.8.** Under the coupling of Section 3.2 (`1 < θ < 2`), almost surely: if `K` is the
Hausdorff limit of a subsequence `D(W^{n_k})`, then `K ⊆ L(X^exc)`. -/
theorem lemma_3_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ}
    (hBpos : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree}
    {X : Ω → D 1 ℝ} (hc : IsLeafSkorokhodCoupling P μ θ q B T X) :
    ∀ᵐ ω ∂P, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ K : Set ℂ, K.Nonempty → IsCompact K →
      K ⊆ Metric.closedBall 0 1 →
      Tendsto (fun k => Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω)) K) atTop (𝓝 0) →
        K ⊆ chordUnion (cadlagChordRelation (X ω)) := by
  exact Proofs.Numbered.Lemma3_8.main hθ hH hq hadm hBpos hBtop hc

/-- **Lemma 3.9.** For `1 < θ < 2`, almost surely, for every face `U` of `L(X^exc)`, with
`Γ = 𝕊¹ ∩ Ū`: (i) `U` is open and convex; (ii) `Γ` is not a singleton; (iii) `1 ∉ Γ`. -/
theorem lemma_3_9 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ U ∈ faces (chordUnion (cadlagChordRelation Z)),
      (IsOpen U ∧ Convex ℝ U) ∧ (¬ ∃ x : ℂ, Metric.sphere (0 : ℂ) 1 ∩ closure U = {x}) ∧
        (1 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 ∩ closure U := by
  exact Proofs.Numbered.Lemma3_9.main hθ

/-- **Proposition 3.10.** For `1 < θ < 2`, almost surely: for every jump time `s` of `X^exc`, with
`t = inf {u > s : X^exc_u = X^exc_{s-}}`, there is a unique face `U` of `L(X^exc)` contained in
`H^s_t` whose closure contains `[e^{-2iπs}, e^{-2iπt}]`; and `s ↦ U` is a bijection from the jump
times of `X^exc` onto the faces of `L(X^exc)`. -/
theorem proposition_3_10 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      let L := chordUnion (cadlagChordRelation Z)
      let IsFaceOf : unitInterval → Set ℂ → Prop := fun s U =>
        let t : unitInterval := sInf {u : unitInterval | s < u ∧ Z u = Function.leftLim Z s}
        U ∈ faces L ∧ U ⊆ halfPlaneAwayFromOne (circlePoint s) (circlePoint t) ∧
          segment ℝ (circlePoint s) (circlePoint t) ⊆ closure U
      (∀ s : unitInterval, 0 < pathJump Z s → ∃! U, IsFaceOf s U) ∧
        ∀ U ∈ faces L, ∃! s : unitInterval, 0 < pathJump Z s ∧ IsFaceOf s U := by
  exact Proofs.Numbered.Proposition3_10.main hθ

/-- **Proposition 4.1.** For `1 < θ < 2`, almost surely, for every jump time `s` of `X`, with
`t = inf {u > s : X_u = X_{s-}}`: (i) for `u ∈ [s,t]`, `H_u ≥ H_s`, with equality iff
`X_u = inf_{[s,u]} X`; (ii) `inf_{[α,s]} H < H_s` for every `α ∈ [0,s)`; (iii)
`inf_{[s,u]} H < H_s` for every `u > t`. -/
theorem proposition_4_1 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ s : ℝ≥0, Function.leftLim f.1 s < f.1 s →
      let H := heightLoc θ f
      let t : ℝ≥0 := sInf {u : ℝ≥0 | s < u ∧ f.1 u = Function.leftLim f.1 s}
      (∀ u, s ≤ u → u ≤ t → H s ≤ H u ∧ (H u = H s ↔ f.1 u = ⨅ r : Set.Icc s u, f.1 r)) ∧
        (∀ α < s, ⨅ r : Set.Icc α s, H r < H s) ∧
        ∀ u, t < u → ⨅ r : Set.Icc s u, H r < H s := by
  exact Proofs.Numbered.Proposition4_1.main hθ

/-- **Proposition 4.2.** For `1 < θ < 2`, almost surely, for every `s < t` with `H_s = H_t` and
`H_u > H_s` on `(s,t)`, and every `ε ∈ (0, (t-s)/2)`, there are `s' ∈ (s, s+ε)` and
`t' ∈ (t-ε, t)`, `s' < t'`, such that (i) `H` has no local minimum at `s'` or `t'`; (ii)
`H_{s'} = H_{t'} = inf_{[s',t']} H` and `H_v = H_{s'}` for some `v ∈ (s',t')`. -/
theorem proposition_4_2 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      let H := heightLoc θ f
      ∀ s t : ℝ≥0, s < t → H s = H t → (∀ u, s < u → u < t → H s < H u) →
        ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - s) / 2 →
          ∃ s' t' : ℝ≥0, (s : ℝ) < s' ∧ (s' : ℝ) < s + ε ∧ (t : ℝ) - ε < t' ∧ t' < t ∧ s' < t' ∧
            ¬ IsLocalMin H s' ∧ ¬ IsLocalMin H t' ∧
            H s' = H t' ∧ H s' = (⨅ r : Set.Icc s' t', H r) ∧
            ∃ v, s' < v ∧ v < t' ∧ H v = H s' := by
  exact Proofs.Numbered.Proposition4_2.main hθ

/-- **Remark 4.3 (1).** Proposition 4.1 for `(X^exc, H^exc)`: almost surely, for every jump time
`s` of `X^exc`, with `t = inf {u > s : X^exc_u = X^exc_{s-}}`: `H^exc_u ≥ H^exc_s` on `[s,t]` with
equality iff `X^exc_u = inf_{[s,u]} X^exc`; `inf_{[α,s]} H^exc < H^exc_s` for `α < s`; and
`inf_{[s,u]} H^exc < H^exc_s` for `u > t`. -/
theorem remark_4_3_i {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))), ∀ s : unitInterval,
      0 < pathJump p.1 s →
      let t : unitInterval := sInf {u : unitInterval | s < u ∧ p.1 u = Function.leftLim p.1 s}
      (∀ u, s ≤ u → u ≤ t → p.2 s ≤ p.2 u ∧ (p.2 u = p.2 s ↔ p.1 u = cadlagWindowInf p.1 s u)) ∧
        (∀ α < s, ⨅ r : Set.Icc α s, p.2 r < p.2 s) ∧
        ∀ u, t < u → ⨅ r : Set.Icc s u, p.2 r < p.2 s := by
  exact Proofs.Numbered.Remark4_3I.main hθ

/-- **Remark 4.3 (2).** Proposition 4.2 for `H^exc`. -/
theorem remark_4_3_ii {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))),
      ∀ s t : unitInterval, s < t → p.2 s = p.2 t → (∀ u ∈ Set.Ioo s t, p.2 s < p.2 u) →
        ∀ ε : ℝ, 0 < ε → ε < ((t : ℝ) - s) / 2 →
          ∃ s' t' : unitInterval, (s : ℝ) < s' ∧ (s' : ℝ) < s + ε ∧ (t : ℝ) - ε < t' ∧ t' < t ∧
            s' < t' ∧ ¬ IsLocalMin p.2 s' ∧ ¬ IsLocalMin p.2 t' ∧
            p.2 s' = p.2 t' ∧ p.2 s' = (⨅ r : Set.Icc s' t', p.2 r) ∧
            ∃ v ∈ Set.Ioo s' t', p.2 v = p.2 s' := by
  exact Proofs.Numbered.Remark4_3Ii.main hθ

/-- **Proposition 4.4.** For `1 < θ < 2`, almost surely: every class `cl(u)` of `~^{H^exc}` with at
least three elements contains a jump time of `X^exc`; and for every jump time `α` of `X^exc`, with
`β = inf {r > α : X^exc_r = X^exc_{α-}}`, `cl(α)` is infinite, `min cl(α) = α`, `max cl(α) = β`,
hence `α ≈^{H^exc} β`. -/
theorem proposition_4_4 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p ∂(excLaw θ : Measure (D 1 ℝ × C(unitInterval, ℝ))),
      let cl : unitInterval → Set unitInterval := fun u => {v | (u, v) ∈ continuousChordRelation p.2}
      (∀ u, 3 ≤ (cl u).encard → ∃ α ∈ cl u, 0 < pathJump p.1 α) ∧
        ∀ α : unitInterval, 0 < pathJump p.1 α →
          let β : unitInterval :=
            sInf {r : unitInterval | α < r ∧ p.1 r = Function.leftLim p.1 α}
          (cl α).Infinite ∧ IsLeast (cl α) α ∧ IsGreatest (cl α) β ∧
            (α, β) ∈ heightChordRelation p.2 := by
  exact Proofs.Numbered.Proposition4_4.main hθ

/-- **Proposition 5.3.** For `1 < θ < 2`, almost surely, for every `t > 0`, the set
`{0 ≤ s ≤ t : S_s = X_s}` has Hausdorff and upper Minkowski dimension `1 - 1/θ`, and
`{0 ≤ s ≤ t : I_s = X_s}` has Hausdorff and upper Minkowski dimension `1/θ`. -/
theorem proposition_5_3 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      let A : Set ℝ := (fun s : ℝ≥0 => (s : ℝ)) '' {s | s ≤ t ∧ supRunning f s = f.1 s}
      let A' : Set ℝ := (fun s : ℝ≥0 => (s : ℝ)) '' {s | s ≤ t ∧ runningInfLoc f s = f.1 s}
      dimH A = ENNReal.ofReal (1 - 1 / θ) ∧ upperMinkowskiDim A = ENNReal.ofReal (1 - 1 / θ) ∧
        dimH A' = ENNReal.ofReal (1 / θ) ∧ upperMinkowskiDim A' = ENNReal.ofReal (1 / θ) := by
  exact Proofs.Numbered.Proposition5_3.main hθ

/-- **Lemma 5.4.** For `1 < θ < 2`, almost surely, for every jump time `a ∈ (0,1)` of `X^exc`, the
set `F̂_a = {u ∈ (0,a) : X^exc_{u-} ≤ inf_{[u,a]} X^exc}` has Hausdorff and upper Minkowski
dimension `1 - 1/θ`. -/
theorem lemma_5_4 {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ a : unitInterval, 0 < a → a < 1 →
      0 < pathJump Z a →
      let F : Set ℝ := Subtype.val ''
        {u : unitInterval | 0 < u ∧ u < a ∧ Function.leftLim Z u ≤ cadlagWindowInf Z u a}
      dimH F = ENNReal.ofReal (1 - 1 / θ) ∧ upperMinkowskiDim F = ENNReal.ofReal (1 - 1 / θ) := by
  exact Proofs.Numbered.Lemma5_4.main hθ

end StableLaminations
