module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Theorem3_3I
public import StableLaminations.Proofs.Numbered.Theorem3_3Ii
public import BGW.Probability.SkorokhodLift

/-!
# Proof of `StableLaminations.exists_isLeafSkorokhodCoupling`

Helper declarations for the proof of `StableLaminations.exists_isLeafSkorokhodCoupling`. The statement itself is frozen in
`StableLaminations.StatementsAux`, whose proof refers to the declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.ExistsIsLeafSkorokhodCoupling

noncomputable section

/-- The leaf-conditioned Skorokhod coupling of Section 3.2. -/
theorem main {μ : PMF ℕ} {θ : ℝ} (hH : HTheta μ θ) :
    ∃ B : ℕ → ℝ, (∀ k, 0 < B k) ∧ Tendsto B atTop atTop ∧
      ∀ q : ℕ → ℕ, Tendsto q atTop atTop → (∀ k, LeafAdmissible μ (q k)) →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (T : ℕ → Ω → PlaneTree) (X : Ω → D 1 ℝ), IsLeafSkorokhodCoupling P μ θ q B T X := by
  obtain ⟨B, hBpos, hBtop, hB⟩ := Theorem3_3Ii.exists_positive_stable_norming hH
  refine ⟨B, hBpos, hBtop, ?_⟩
  intro q hq hadm
  obtain ⟨a, ha⟩ := hH.2
  let _ : MeasurableSpace PlaneTree := ⊤
  let P : ℕ → ProbabilityMeasure PlaneTree := fun n => (leafTreeLaw μ (q n)).map toPlaneTree
  let g : ℕ → PlaneTree → D 1 ℝ × ℝ := fun _ t =>
    (stepPath t.increments (B t.size), leafClockError t.increments)
  have hg : ∀ n, Measurable (g n) := fun _ => measurable_of_countable _
  have hlim : Tendsto (fun n => (P n).map (g n)) atTop
      (𝓝 ((levyExcLaw θ).map (fun Z => (Z, (0 : ℝ))))) := by
    apply (tendsto_leafTreeLaw_rescaledLuka_prod_leafClockError
      ha.critical ha.nondegenerate hB hq hadm).congr'
    filter_upwards [] with n
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun τ =>
        (rescaledLuka (treeSize τ) (B (treeSize τ)) τ,
          leafClockError (toPlaneTree τ).increments))
      (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) =
      Measure.map (g n) (Measure.map toPlaneTree
        (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree))
    rw [Measure.map_map (hg n) measurable_toPlaneTree]
    apply Measure.map_congr
    have hfin : ∀ᵐ τ ∂(leafTreeLaw μ (q n) : Measure LocallyFinite.Tree),
        LocallyFinite.FiniteVertices τ := by
      filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hadm n)] with τ hτ
      exact hτ.1
    filter_upwards [hfin] with τ hτ
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).2 hτ
    simp only [Function.comp_apply, g, toPlaneTree_toLocallyFinite]
    rw [← treeSize_toLocallyFinite t, rescaledLuka_eq_stepPath _ t.finiteVertices_toLocallyFinite,
      treeIncrements_toLocallyFinite]
  obtain ⟨T, X, Y, hT, hX, hY, hgraph, hYlaw, hae⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P g hg
      ((levyExcLaw θ).map (fun Z => (Z, (0 : ℝ)))) hlim
  let Z : unitInterval → D 1 ℝ := fun ω => (Y ω).1
  have hZ : Measurable Z := measurable_fst.comp hY
  have hZlaw : Measure.map Z (volume : Measure unitInterval) =
      (levyExcLaw θ : Measure (D 1 ℝ)) := by
    calc
      Measure.map Z volume = Measure.map Prod.fst (Measure.map Y volume) := by
        rw [Measure.map_map measurable_fst hY]
        rfl
      _ = Measure.map Prod.fst ((levyExcLaw θ).map (fun Z => (Z, (0 : ℝ)))) := by rw [hYlaw]
      _ = (levyExcLaw θ : Measure (D 1 ℝ)) := by
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (g := Prod.fst)
          (f := fun Z : D 1 ℝ => (Z, (0 : ℝ))) measurable_fst (by fun_prop)]
        simp only [Function.comp_def]
        rw [show (fun x : D 1 ℝ => x) = id from rfl, Measure.map_id]
  have hYpair : ∀ᵐ ω ∂(volume : Measure unitInterval), Y ω = (Z ω, 0) := by
    apply ae_of_ae_map hY.aemeasurable
      (p := fun y : D 1 ℝ × ℝ => y = (y.1, 0))
    rw [hYlaw]
    apply (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_eq_fun measurable_id (measurable_fst.prodMk measurable_const))).2
    exact Eventually.of_forall fun _ => rfl
  have hconv : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => leafClockError (T n ω).increments) atTop (𝓝 0) ∧
        Tendsto (fun n => stepPath (T n ω).increments (B (T n ω).size)) atTop
          (𝓝 (Z ω)) := by
    filter_upwards [hae, hYpair] with ω hω hYω
    rw [hYω] at hω
    constructor
    · simpa only [hω.1, Function.comp_def, g] using
        continuous_snd.continuousAt.tendsto.comp hω.2
    · simpa only [hω.1, Function.comp_def, g] using
        continuous_fst.continuousAt.tendsto.comp hω.2
  have hTplane (n : ℕ) : Measure.map (T n) (volume : Measure unitInterval) =
      (P n : Measure PlaneTree) := by
    calc
      Measure.map (T n) volume = Measure.map Prod.fst
          (Measure.map (fun ω => (T n ω, X n ω)) volume) := by
        rw [Measure.map_map measurable_fst ((hT n).prodMk (hX n))]
        rfl
      _ = Measure.map Prod.fst (Measure.map (fun t => (t, g n t)) (P n : Measure PlaneTree)) := by
        rw [hgraph n]
      _ = (P n : Measure PlaneTree) := by
        rw [Measure.map_map measurable_fst (by fun_prop)]
        simp only [Function.comp_def]
        rw [show (fun x : PlaneTree => x) = id from rfl, Measure.map_id]
  have hTlaw (n : ℕ) : Measure.map (fun ω => (T n ω).toLocallyFinite) volume =
      (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) := by
    calc
      Measure.map (fun ω => (T n ω).toLocallyFinite) volume =
          Measure.map (fun t : PlaneTree => t.toLocallyFinite) (Measure.map (T n) volume) := by
        rw [Measure.map_map (measurable_of_countable _) (hT n)]
        rfl
      _ = Measure.map (fun t : PlaneTree => t.toLocallyFinite) (P n : Measure PlaneTree) := by
        rw [hTplane n]
      _ = Measure.map (fun τ => (toPlaneTree τ).toLocallyFinite)
          (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) := by
        dsimp only [P]
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_map (measurable_of_countable _) measurable_toPlaneTree]
        rfl
      _ = (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) := by
        have hid : (fun τ => (toPlaneTree τ).toLocallyFinite) =ᵐ[
            (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree)] id := by
          filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hadm n)] with τ hτ
          obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).2 hτ.1
          simp only [toPlaneTree_toLocallyFinite, id_eq]
        calc
          Measure.map (fun τ => (toPlaneTree τ).toLocallyFinite)
              (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) =
              Measure.map id (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) :=
            Measure.map_congr hid
          _ = (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) := Measure.map_id
  have htleaf (n : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval),
      (T n ω).degrees.count 0 = q n := by
    have hleaf : ∀ᵐ τ ∂(leafTreeLaw μ (q n) : Measure LocallyFinite.Tree),
        τ ∈ LocallyFinite.leafCountEvent (q n) := by
      rw [coe_leafTreeLaw (hadm n)]
      exact ProbabilityTheory.ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent (q n))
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
    change ∀ᵐ t ∂(P n : Measure PlaneTree), t.degrees.count 0 = q n at hm
    rw [← hTplane n] at hm
    exact (ae_map_iff (hT n).aemeasurable (by exact trivial)).1 hm
  refine ⟨unitInterval, inferInstance, (volume : Measure unitInterval), inferInstance,
    T, Z, hTlaw, hZlaw, ?_⟩
  filter_upwards [hconv, ae_all_iff.mpr htleaf] with ω hω hleaves
  refine ⟨?_, hω.2⟩
  apply hω.1.congr'
  filter_upwards [] with n
  exact Theorem3_3I.leafClockError_eq_leafClockDeviation (T n ω) (hleaves n)

end

end StableLaminations.Proofs.Numbered.ExistsIsLeafSkorokhodCoupling
