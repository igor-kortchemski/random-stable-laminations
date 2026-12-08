module

public import StableLaminations.Defs

/-!
# Proof of Theorem 3.1 (`1 < θ < 2`)

Helper declarations for the proof of Theorem 3.1 (`1 < θ < 2`). The statement itself is frozen in
`StableLaminations.Statements` (`StableLaminations.theorem_3_1_stable`), whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open BGW.LocallyFinite hiding leafCountEvent
open scoped ENNReal

namespace StableLaminations

namespace Proofs.Theorem3_1Stable

/-- Measures supported on one finite set agree when all their singleton masses agree. -/
private theorem measure_ext_of_finite_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (S : Finset α)
    (hμ : μ (↑S : Set α)ᶜ = 0) (hν : ν (↑S : Set α)ᶜ = 0)
    (h : ∀ x, μ {x} = ν {x}) : μ = ν := by
  ext A hA
  have expand (ρ : Measure α) (hρ : ρ (↑S : Set α)ᶜ = 0) :
      ρ A = ∑' k : (S : Set α), ρ (A ∩ {k.1}) := by
    have hdiff : ρ (A \ (↑S : Set α)) = 0 := measure_mono_null (fun _ hx => hx.2) hρ
    have hinter : ρ A = ρ (A ∩ (↑S : Set α)) := by
      rw [← measure_inter_add_sdiff A S.measurableSet, hdiff, add_zero]
    have hunion : A ∩ (↑S : Set α) = ⋃ k : (S : Set α), A ∩ {k.1} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion.2 ⟨⟨x, hx.2⟩, hx.1, rfl⟩
      · intro hx
        obtain ⟨k, hxA, hxk⟩ := Set.mem_iUnion.1 hx
        refine ⟨hxA, ?_⟩
        have heq : x = k.1 := by simpa using hxk
        simp [heq]
    have hdisjoint : Pairwise (Function.onFun Disjoint fun k : (S : Set α) => A ∩ {k.1}) := by
      intro k l hkl
      simp only [Function.onFun, Set.disjoint_left, Set.mem_inter_iff, Set.mem_singleton_iff]
      rintro x ⟨-, hx⟩ ⟨-, hx'⟩
      exact hkl (Subtype.ext (hx.symm.trans hx'))
    rw [hinter, hunion, measure_iUnion hdisjoint
      (fun k => hA.inter (measurableSet_singleton k.1))]
  rw [expand μ hμ, expand ν hν]
  apply tsum_congr
  intro k
  by_cases hk : k.1 ∈ A <;> simp [hk, h k.1]

/-- Positive dissection mass implies leaf-admissibility in the geometric range. -/
private theorem leafAdmissible_of_dissectionNormalizer_pos {μ : PMF ℕ} {n : ℕ}
    (hc : IsCritical μ) (hμ1 : μ 1 = 0) (hn : 2 ≤ n)
    (hZ : 0 < dissectionNormalizer μ n) : LeafAdmissible μ n := by
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hpos : 0 < leafOnlyNormalizer μ n :=
    (leafOnlyNormalizer_pos_iff_dissection μ (hc.apply_zero_ne_zero hne) hn).2 hZ
  change bienaymeLaw μ.toMeasure (BGW.LocallyFinite.leafCountEvent n) ≠ 0
  rw [BGW.LocallyFinite.bienaymeLaw_leafCountEvent μ hμ1]
  exact hpos.ne'

/-- The polygon Boltzmann law and the leaf-conditioned tree law have the same compact coding. -/
theorem boltzmannDissectionLaw_eq_leafConditioned {μ : PMF ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hZ : 0 < dissectionNormalizer μ n) (hadm : LeafAdmissible μ n) (hμ1 : μ 1 = 0) :
    boltzmannDissectionLaw μ n hZ = leafConditionedDissectionLaw μ n := by
  classical
  let K := NonemptyCompacts ClosedDisk
  let S : Finset K := Finset.univ.image (polygonDissectionCompact (n := n))
  let _ : MeasurableSpace PlaneTree := ⊤
  let _ : MeasurableSpace (PolygonDissection n) := ⊤
  have hNoUnary : ∀ᵐ τ ∂(leafTreeLaw μ n : Measure LocallyFinite.Tree),
      0 ∉ (toPlaneTree τ).increments := by
    have h := ae_noUnary_leafTreeLaw hadm hμ1
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff measurable_toPlaneTree.aemeasurable (by exact trivial)] at h
    exact h
  have hleaf : ∀ᵐ τ ∂(leafTreeLaw μ n : Measure LocallyFinite.Tree),
      τ ∈ LocallyFinite.leafCountEvent n := by
    rw [coe_leafTreeLaw hadm]
    exact ProbabilityTheory.ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent n)
  have hK : MeasurableSet (↑S : Set K) := S.measurableSet
  have hF : Measurable (treeDissection ∘ toPlaneTree) :=
    measurable_treeDissection_comp_toPlaneTree
  have hright : (leafConditionedDissectionLaw μ n : Measure K) (↑S : Set K)ᶜ = 0 := by
    rw [leafConditionedDissectionLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hF hK.compl, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hNoUnary, hleaf] with τ hnu hτ
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    obtain ⟨t, rfl, ht⟩ := hτ
    rw [toPlaneTree_toLocallyFinite] at hnu
    have hmem : treeDissection t ∈
        treeDissection '' {t : PlaneTree | 0 ∉ t.increments ∧ t.degreeCount 0 = n} :=
      ⟨t, ⟨hnu, ht⟩, rfl⟩
    rw [treeDissection_range_eq_polygonDissectionCompact hn] at hmem
    obtain ⟨D, -, hD⟩ := hmem
    apply Finset.mem_image.mpr ⟨D, Finset.mem_univ _, ?_⟩
    simpa only [Function.comp_apply, toPlaneTree_toLocallyFinite] using hD
  have hleft : (boltzmannDissectionLaw μ n hZ : Measure K) (↑S : Set K)ᶜ = 0 := by
    change Measure.map polygonDissectionCompact (dissectionPMF μ n hZ).toMeasure
      (↑S : Set K)ᶜ = 0
    rw [Measure.map_apply (measurable_of_countable _) hK.compl]
    have hzero : (polygonDissectionCompact (n := n)) ⁻¹' (↑S : Set K)ᶜ = ∅ := by
      ext D
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact h (Finset.mem_image.mpr ⟨D, Finset.mem_univ _, rfl⟩)
    rw [hzero]
    exact measure_empty
  have hleftAtom (D : PolygonDissection n) :
      (boltzmannDissectionLaw μ n hZ : Measure K) {polygonDissectionCompact D} =
        dissectionWeight μ D / dissectionNormalizer μ n := by
    change Measure.map polygonDissectionCompact (dissectionPMF μ n hZ).toMeasure
      {polygonDissectionCompact D} = _
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : polygonDissectionCompact ⁻¹' {polygonDissectionCompact D} = {D} := by
      ext E
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => polygonDissectionCompact_injective hn h, fun h => by rw [h]⟩
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), dissectionPMF_apply]
  have hatom (L : K) : (boltzmannDissectionLaw μ n hZ : Measure K) {L} =
      (leafConditionedDissectionLaw μ n : Measure K) {L} := by
    by_cases hL : L ∈ (↑S : Set K)
    · obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hL
      rw [hleftAtom, leafConditionedDissectionLaw_apply_singleton_boltzmann hn hadm hμ1]
      rfl
    · have hnot : {L} ⊆ (↑S : Set K)ᶜ := Set.singleton_subset_iff.mpr hL
      rw [measure_mono_null hnot hleft, measure_mono_null hnot hright]
  apply ProbabilityMeasure.toMeasure_injective
  exact measure_ext_of_finite_support S hleft hright hatom

/-- **Theorem 3.1** (`1 < θ < 2`). -/
theorem main {μ : PMF ℕ} {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (hH : HTheta μ θ)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hZ : ∀ k, 0 < dissectionNormalizer μ (q k)) :
    Tendsto (fun k => boltzmannDissectionLaw μ (q k) (hZ k)) atTop
      (𝓝 ((levyExcLaw θ).map cadlagCompacts)) := by
  obtain ⟨hμ1, B, hdomain⟩ := hH
  have hc : IsCritical μ := hdomain.critical
  have hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B :=
    hdomain.isRealStableAttracted
  have hev : ∀ᶠ k in atTop, 2 ≤ q k := hq.eventually (eventually_ge_atTop 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hn (k : ℕ) : 2 ≤ q (k + N) := hN _ (by omega)
  have hadm (k : ℕ) : LeafAdmissible μ (q (k + N)) :=
    leafAdmissible_of_dissectionNormalizer_pos hc hμ1 (hn k) (hZ (k + N))
  have hlim := tendsto_leafConditionedDissectionLaw_stable hc hμ1 hB hθ
    (hq.comp (tendsto_add_atTop_nat N)) hadm
  apply (tendsto_add_atTop_iff_nat
    (f := fun k => boltzmannDissectionLaw μ (q k) (hZ k)) N).mp
  refine hlim.congr' (Eventually.of_forall fun k => ?_)
  exact (boltzmannDissectionLaw_eq_leafConditioned (hn k) (hZ (k + N)) (hadm k) hμ1).symm

end Proofs.Theorem3_1Stable

end StableLaminations
