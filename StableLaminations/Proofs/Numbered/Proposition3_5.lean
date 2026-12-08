module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Lemma3_6
public import StableLaminations.Proofs.Numbered.Theorem3_3I
public import StableLaminations.Proofs.Numbered.Theorem3_3Ii
public import StableLaminations.Proofs.Numbered.Proposition1_8
public import BGW.Laminations.ConditionedDissection
public import BGW.ContinuumTrees.ContourAdapters
public import BGW.Skorokhod.Separable
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Proof of `StableLaminations.proposition_3_5`

The leaf-conditioned coupling supplies a uniform leaf clock. The library's deterministic càdlàg
approximation theorem then gives convergence of the compact codings; the discrete and pathwise
coding identities identify this with the frozen statement of Proposition 3.5.

The coupling only prescribes laws. The tree maps are almost everywhere measurable for all large
indices: otherwise the conditioned tree law would be a Dirac mass, and by Theorem 3.3 (ii) Dirac
masses cannot converge weakly to `levyExcLaw θ`, which charges two disjoint open sets.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition3_5

/-! ### Measurability of the coupled trees -/

/-- A probability measure on a hereditarily Lindelöf Hausdorff space which is not a Dirac mass
charges two disjoint open sets. -/
theorem exists_disjoint_open_pos {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [T2Space E] [HereditarilyLindelofSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : ∀ z, ν ≠ Measure.dirac z) :
    ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ 0 < ν U ∧ 0 < ν V := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  by_cases hsub : ν.support ⊆ {x}
  · exfalso
    apply hν x
    have hc : ν {x}ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsub) (Measure.measure_compl_support (μ := ν))
    ext A hA
    rw [Measure.dirac_apply' x hA]
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, Pi.one_apply]
      apply (prob_compl_eq_zero_iff hA).mp
      refine measure_mono_null (show Aᶜ ⊆ {x}ᶜ from fun y hy hyx => hy ?_) hc
      rw [Set.mem_singleton_iff.mp hyx]
      exact hxA
    · rw [Set.indicator_of_notMem hxA]
      refine measure_mono_null (show A ⊆ {x}ᶜ from fun y hy hyx => hxA ?_) hc
      rw [← Set.mem_singleton_iff.mp hyx]
      exact hy
  · obtain ⟨y, hy, hyx⟩ := Set.not_subset.mp hsub
    have hxy : x ≠ y := fun h => hyx (by rw [← h]; exact Set.mem_singleton x)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
    exact ⟨U, V, hU, hV, hUV, (Measure.mem_support_iff_forall x).mp hx U (hU.mem_nhds hxU),
      (Measure.mem_support_iff_forall y).mp hy V (hV.mem_nhds hyV)⟩

/-- Along an admissible sequence, the conditioned tree laws are eventually not Dirac masses:
their rescaled Łukasiewicz paths converge in law to `levyExcLaw θ` (Theorem 3.3 (ii)), which
charges two disjoint open sets. -/
theorem eventually_leafTreeLaw_ne_dirac {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (hH : HTheta μ θ) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hadm : ∀ k, LeafAdmissible μ (q k)) :
    ∀ᶠ n in atTop, ∀ c : LocallyFinite.Tree,
      (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) ≠ Measure.dirac c := by
  obtain ⟨B, -, -, hconv⟩ := Theorem3_3Ii.main hH
  have hlim := hconv q hq hadm
  obtain ⟨U, V, hU, hV, hUV, hUpos, hVpos⟩ :=
    exists_disjoint_open_pos (levyExcLaw θ : Measure (D 1 ℝ)) (Lemma3_6.levyExcLaw_ne_dirac hθ)
  have hUe := eventually_lt_of_lt_liminf
    (hUpos.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU))
  have hVe := eventually_lt_of_lt_liminf
    (hVpos.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hV))
  filter_upwards [hUe, hVe] with n hUn hVn c hc
  have hF : Measurable (fun τ : LocallyFinite.Tree =>
      stepPath (toPlaneTree τ).increments (B (toPlaneTree τ).size)) :=
    BGW.ContinuumTrees.FiniteTree.measurable_comp_of_top (fun τ => toPlaneTree τ)
      measurable_toPlaneTree (fun t : PlaneTree => stepPath t.increments (B t.size))
  rw [ProbabilityMeasure.toMeasure_map, hc, Measure.map_dirac' hF] at hUn hVn
  by_cases hcU : stepPath (toPlaneTree c).increments (B (toPlaneTree c).size) ∈ U
  · have hcV := Set.disjoint_left.mp hUV hcU
    rw [Measure.dirac_apply' _ hV.measurableSet, Set.indicator_of_notMem hcV] at hVn
    exact lt_irrefl _ hVn
  · rw [Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_notMem hcU] at hUn
    exact lt_irrefl _ hUn

/-- The tree maps of the coupling are almost everywhere measurable for all large indices. -/
theorem eventually_aemeasurable_tree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (hH : HTheta μ θ)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k))
    {T : ℕ → Ω → PlaneTree}
    (hlaw : ∀ n, Measure.map (fun ω => (T n ω).toLocallyFinite) P =
      (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree)) :
    ∀ᶠ n in atTop, AEMeasurable (fun ω => (T n ω).toLocallyFinite) P := by
  filter_upwards [eventually_leafTreeLaw_ne_dirac hθ hH hq hadm] with n hn
  by_contra hm
  exact hn _ ((hlaw n).symm.trans
    (Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero P)))

/-- Almost surely, for all large indices the coupled tree has no vertex with exactly one child and
has the prescribed number of leaves. -/
theorem ae_eventually_tree_support {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : PMF ℕ} {q : ℕ → ℕ} (hμ1 : μ 1 = 0) (hadm : ∀ n, LeafAdmissible μ (q n))
    {T : ℕ → Ω → PlaneTree}
    (hT : ∀ᶠ n in atTop, AEMeasurable (fun ω => (T n ω).toLocallyFinite) P)
    (hlaw : ∀ n, Measure.map (fun ω => (T n ω).toLocallyFinite) P =
      (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 ∉ (T n ω).increments ∧ (T n ω).degrees.count 0 = q n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hT
  let _ : MeasurableSpace PlaneTree := ⊤
  have hone (n : ℕ) (hn : N ≤ n) :
      ∀ᵐ ω ∂P, 0 ∉ (T n ω).increments ∧ (T n ω).degrees.count 0 = q n := by
    have hmap : Measure.map (fun ω => T n ω) P =
        Measure.map toPlaneTree (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) := by
      calc
        Measure.map (fun ω => T n ω) P =
            Measure.map (toPlaneTree ∘ fun ω => (T n ω).toLocallyFinite) P := by
          apply Measure.map_congr
          filter_upwards [] with ω
          exact (toPlaneTree_toLocallyFinite (T n ω)).symm
        _ = Measure.map toPlaneTree (Measure.map (fun ω => (T n ω).toLocallyFinite) P) :=
          (measurable_toPlaneTree.aemeasurable.map_map_of_aemeasurable (hN n hn)).symm
        _ = Measure.map toPlaneTree (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) := by
          rw [hlaw n]
    have hTplane : AEMeasurable (fun ω => T n ω) P := by
      simpa only [Function.comp_def, toPlaneTree_toLocallyFinite] using
        measurable_toPlaneTree.comp_aemeasurable (hN n hn)
    have hnoUnary : ∀ᵐ ω ∂P, 0 ∉ (T n ω).increments := by
      have h := ae_noUnary_leafTreeLaw (hadm n) hμ1
      change ∀ᵐ t ∂(Measure.map toPlaneTree
        (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree)), 0 ∉ t.increments at h
      rw [← hmap] at h
      exact ae_of_ae_map hTplane h
    have hleaves : ∀ᵐ ω ∂P, (T n ω).degrees.count 0 = q n := by
      have hleaf : ∀ᵐ τ ∂(leafTreeLaw μ (q n) : Measure LocallyFinite.Tree),
          τ ∈ LocallyFinite.leafCountEvent (q n) := by
        rw [coe_leafTreeLaw (hadm n)]
        exact ProbabilityTheory.ae_cond_mem
          (Vervaat.Discrete.measurableSet_leafCountEvent (q n))
      have hsrc : ∀ᵐ τ ∂(leafTreeLaw μ (q n) : Measure LocallyFinite.Tree),
          (toPlaneTree τ).degrees.count 0 = q n := by
        filter_upwards [hleaf] with τ hτ
        obtain ⟨t, rfl, ht⟩ := hτ
        change (toPlaneTree t.toLocallyFinite).degreeCount 0 = q n
        rw [toPlaneTree_toLocallyFinite]
        exact ht
      have hm : ∀ᵐ t ∂(Measure.map toPlaneTree
          (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree)), t.degrees.count 0 = q n :=
        (ae_map_iff measurable_toPlaneTree.aemeasurable (by exact trivial)).2 hsrc
      rw [← hmap] at hm
      exact ae_of_ae_map hTplane hm
    filter_upwards [hnoUnary, hleaves] with ω h1 h2 using ⟨h1, h2⟩
  have hall : ∀ᵐ ω ∂P, ∀ n, N ≤ n →
      0 ∉ (T n ω).increments ∧ (T n ω).degrees.count 0 = q n := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · filter_upwards [hone n hn] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hn
  filter_upwards [hall] with ω hω
  exact eventually_atTop.mpr ⟨N, hω⟩

/-! ### Coding identities -/

/-- The planar image of a raw coded relation is its union of chords. -/
theorem image_codedSet_eq_chordUnion {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) :
    Subtype.val '' codedSet R = chordUnion R := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · exact Set.mem_iUnion₂.mpr ⟨(0, 0), hdiag 0, hz⟩
    · obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
      exact Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩
  · intro hx
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hx
    have hxD : x ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset
        (boundaryPoint p.1).2 (boundaryPoint p.2).2 hx
    exact ⟨⟨x, hxD⟩, Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩), rfl⟩

private theorem toPlane_cadlagCompacts_eq_chordUnion (Z : D 1 ℝ)
    (hcoe : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z)) :
    toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) := by
  rw [toPlane, hcoe]
  exact image_codedSet_eq_chordUnion (cadlagChordRelation_refl Z)

/-- Bridge B1 in the form used here: on trees with at least two leaves and no vertex with exactly
one child, the paper's drawing `D(W(τ))` is the planar image of the library's walk coding. -/
theorem lukasiewiczDissection_eq_toPlane_walkCompacts {t : PlaneTree} (ht : t ≠ PlaneTree.leaf)
    (hu : 0 ∉ t.increments) :
    lukasiewiczDissection t = toPlane (walkCompacts t.increments) := by
  rw [Proposition1_8.lukasiewiczDissection_eq_toPlane t ht hu, walkCompacts_eq_treeDissection]

/-- A tree with `q ≥ 2` leaves is not the one-vertex tree. -/
theorem ne_leaf_of_count {t : PlaneTree} {q : ℕ} (hq : 2 ≤ q) (hl : t.degrees.count 0 = q) :
    t ≠ PlaneTree.leaf := by
  intro hleaf
  have hone : PlaneTree.leaf.degrees.count 0 = 1 := by decide
  rw [hleaf, hone] at hl
  omega

/-- Hausdorff convergence in the closed disk becomes Hausdorff convergence of planar images. -/
theorem tendsto_plane_hausdorffDist {K : ℕ → NonemptyCompacts ClosedDisk}
    {L : NonemptyCompacts ClosedDisk} (h : Tendsto K atTop (𝓝 L)) :
    Tendsto (fun n => Metric.hausdorffDist (toPlane (K n)) (toPlane L)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => dist (K n) L) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp h
  apply hd.congr'
  filter_upwards [] with n
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, ← Metric.hausdorffDist_image
    (isometry_subtype_coe (s := Metric.closedBall (0 : ℂ) 1))]
  rfl

/-! ### Proposition 3.5 -/

/-- **Proposition 3.5.** -/
theorem main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ}
    (hBpos : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree}
    {X : Ω → D 1 ℝ} (hc : IsLeafSkorokhodCoupling P μ θ q B T X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Metric.hausdorffDist (lukasiewiczDissection (T n ω))
      (chordUnion (cadlagChordRelation (X ω)))) atTop (𝓝 0) := by
  -- The growth of the norming sequence is not needed: the coupling gives the convergence.
  have _ : Tendsto B atTop atTop := hBtop
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hX : AEMeasurable X P := Lemma3_6.aemeasurable_of_map_eq_levyExcLaw hθ' hc.2.1
  have hT := eventually_aemeasurable_tree hθ' hH hq hadm hc.1
  have hend := levyExcLaw_endpoints_pos hθ'
  have hjump := ae_leftLim_le_levyExcLaw hθ'
  have hreg := ae_stableLaminationRegularity_levyExcLaw hθ
  rw [← hc.2.1] at hend hjump hreg
  have hsupp := ae_eventually_tree_support hH.1 hadm hT hc.1
  have hclock := Lemma3_6.uniformLeafClock_of_leafDeviation hq (hc.2.2.mono fun ω h => h.1)
  filter_upwards [hc.2.2, hclock, ae_of_ae_map hX hend, ae_of_ae_map hX hjump,
    ae_of_ae_map hX hreg, hsupp] with ω hω hclockω he hj hr hs
  obtain ⟨hZ0, hZpos, hZ1, _⟩ := he
  obtain ⟨hdense, hmin, hafter, hbefore, hlocal⟩ := hr
  have hcomp := tendsto_walkCompacts (X ω) (fun n => (T n ω).increments)
    (fun n => B (T n ω).size) (fun n => (T n ω).isTreeExcursion_increments)
    (fun n => hBpos _) hω.2 hclockω hZ0 hZ1 hZpos hj hdense hmin hafter hbefore hlocal
  have hplane := tendsto_plane_hausdorffDist hcomp
  have hcoe := coe_cadlagCompacts (X ω) hZ0 hZ1 hZpos hj hmin hafter hbefore hlocal
  rw [toPlane_cadlagCompacts_eq_chordUnion (X ω) hcoe] at hplane
  apply hplane.congr'
  filter_upwards [hs, hq.eventually_ge_atTop 2] with n hn hn2
  rw [lukasiewiczDissection_eq_toPlane_walkCompacts (ne_leaf_of_count hn2 hn.2) hn.1]

/-- Under the coupling, almost surely every compact Hausdorff limit of a subsequence of `D(W^n)`
is the full lamination `L(X^exc)`. -/
theorem eq_chordUnion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ}
    (hBpos : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree}
    {X : Ω → D 1 ℝ} (hc : IsLeafSkorokhodCoupling P μ θ q B T X) :
    ∀ᵐ ω ∂P, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ K : Set ℂ, K.Nonempty → IsCompact K →
      Tendsto (fun k => Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω)) K) atTop
        (𝓝 0) →
        chordUnion (cadlagChordRelation (X ω)) = K := by
  have hfull := main hθ hH hq hadm hBpos hBtop hc
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hX : AEMeasurable X P := Lemma3_6.aemeasurable_of_map_eq_levyExcLaw hθ' hc.2.1
  have hT := eventually_aemeasurable_tree hθ' hH hq hadm hc.1
  have hend := levyExcLaw_endpoints_pos hθ'
  have hjump := ae_leftLim_le_levyExcLaw hθ'
  have hreg := ae_stableLaminationRegularity_levyExcLaw hθ
  rw [← hc.2.1] at hend hjump hreg
  have hsupp := ae_eventually_tree_support hH.1 hadm hT hc.1
  filter_upwards [hfull, ae_of_ae_map hX hend, ae_of_ae_map hX hjump,
    ae_of_ae_map hX hreg, hsupp] with ω hω he hj hr hs
  obtain ⟨hZ0, hZpos, hZ1, _⟩ := he
  obtain ⟨_, hmin, hafter, hbefore, hlocal⟩ := hr
  intro φ hφ K hKn hKc hKlim
  have hφlim := hω.comp hφ.tendsto_atTop
  have hcoe := coe_cadlagCompacts (X ω) hZ0 hZ1 hZpos hj hmin hafter hbefore hlocal
  have hto := toPlane_cadlagCompacts_eq_chordUnion (X ω) hcoe
  have hAc : IsCompact (chordUnion (cadlagChordRelation (X ω))) := by
    rw [← hto]
    exact (cadlagCompacts (X ω)).isCompact.image continuous_subtype_val
  have hAn : (chordUnion (cadlagChordRelation (X ω))).Nonempty := by
    rw [← hto]
    exact (cadlagCompacts (X ω)).nonempty.image _
  have hgood : ∀ᶠ k in atTop, 0 ∉ (T (φ k) ω).increments ∧
      (T (φ k) ω).degrees.count 0 = q (φ k) ∧ 2 ≤ q (φ k) :=
    hφ.tendsto_atTop.eventually (p := fun n => 0 ∉ (T n ω).increments ∧
      (T n ω).degrees.count 0 = q n ∧ 2 ≤ q n)
      ((hs.and (hq.eventually_ge_atTop 2)).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  have hdiscrete (k : ℕ) (hk : 0 ∉ (T (φ k) ω).increments ∧
      (T (φ k) ω).degrees.count 0 = q (φ k) ∧ 2 ≤ q (φ k)) :
      (lukasiewiczDissection (T (φ k) ω)).Nonempty ∧
        lukasiewiczDissection (T (φ k) ω) ⊆ Metric.closedBall 0 1 := by
    rw [lukasiewiczDissection_eq_toPlane_walkCompacts (ne_leaf_of_count hk.2.2 hk.2.1) hk.1]
    refine ⟨(walkCompacts (T (φ k) ω).increments).nonempty.image _, ?_⟩
    rintro z ⟨w, _, rfl⟩
    exact w.property
  have hfin : Metric.hausdorffEDist (chordUnion (cadlagChordRelation (X ω))) K ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAn hKn hAc.isBounded hKc.isBounded
  have hdist : Tendsto (fun _ : ℕ => (Metric.hausdorffDist
      (chordUnion (cadlagChordRelation (X ω))) K : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero'
      (g := fun k : ℕ => Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω))
        (chordUnion (cadlagChordRelation (X ω))) +
          Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω)) K)
      (Eventually.of_forall fun _ => Metric.hausdorffDist_nonneg) ?_
      (by simpa only [add_zero, Function.comp_def] using hφlim.add hKlim)
    filter_upwards [hgood] with k hk
    obtain ⟨hnD, hbD⟩ := hdiscrete k hk
    have hmid : Metric.hausdorffEDist (lukasiewiczDissection (T (φ k) ω))
        (chordUnion (cadlagChordRelation (X ω))) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hnD hAn
        ((Metric.isBounded_closedBall).subset hbD) hAc.isBounded
    calc
      Metric.hausdorffDist (chordUnion (cadlagChordRelation (X ω))) K ≤
          Metric.hausdorffDist (chordUnion (cadlagChordRelation (X ω)))
              (lukasiewiczDissection (T (φ k) ω)) +
            Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω)) K :=
        Metric.hausdorffDist_triangle (by rw [Metric.hausdorffEDist_comm]; exact hmid)
      _ = Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω))
              (chordUnion (cadlagChordRelation (X ω))) +
            Metric.hausdorffDist (lukasiewiczDissection (T (φ k) ω)) K := by
        rw [Metric.hausdorffDist_comm]
  have hzero : Metric.hausdorffDist (chordUnion (cadlagChordRelation (X ω))) K = 0 :=
    (tendsto_nhds_unique hdist tendsto_const_nhds).symm
  exact (hAc.isClosed.hausdorffDist_zero_iff_eq hKc.isClosed hfin).mp hzero

end StableLaminations.Proofs.Numbered.Proposition3_5
