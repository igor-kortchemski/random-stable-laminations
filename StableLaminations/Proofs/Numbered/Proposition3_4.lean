module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Proposition3_5
public import StableLaminations.Proofs.BrownianCompacts

/-!
# Proof of `StableLaminations.proposition_3_4`

The continuous Brownian representative supplied by the Vervaat section has distinct local minima.
The library's deterministic Brownian dissection convergence then gives Proposition 3.4 after the
finite-tree and raw-chord coding identifications. The measurability of the coupled path and trees
comes from the non-degeneracy of `levyExcLaw 2` (see `Proposition3_5`).
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition3_4

/-- **Proposition 3.4.** -/
theorem main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : PMF ℕ} (hH : HTheta μ 2) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hadm : ∀ k, LeafAdmissible μ (q k)) {B : ℕ → ℝ} (hBpos : ∀ k, 0 < B k)
    (hBtop : Tendsto B atTop atTop) {T : ℕ → Ω → PlaneTree} {X : Ω → D 1 ℝ}
    (hc : IsLeafSkorokhodCoupling P μ 2 q B T X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Metric.hausdorffDist (lukasiewiczDissection (T n ω))
      (chordUnion (minimalityChordRelation (X ω)))) atTop (𝓝 0) := by
  -- The growth of the norming sequence is not needed: the coupling gives the convergence.
  have _ : Tendsto B atTop atTop := hBtop
  have hθ : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hX : AEMeasurable X P := Lemma3_6.aemeasurable_of_map_eq_levyExcLaw hθ hc.2.1
  have hT := Proposition3_5.eventually_aemeasurable_tree hθ hH hq hadm hc.1
  obtain ⟨g, -, -, hgood⟩ := ConditionedDissection.exists_brownian_path_section
  rw [← hc.2.1] at hgood
  have hsupp := Proposition3_5.ae_eventually_tree_support hH.1 hadm hT hc.1
  have hclock := Lemma3_6.uniformLeafClock_of_leafDeviation hq (hc.2.2.mono fun ω h => h.1)
  filter_upwards [hc.2.2, hclock, ae_of_ae_map hX hgood, hsupp]
    with ω hω hclockω he hs
  obtain ⟨heq, hreg, hloop, hmin⟩ := he
  let e := Real.sqrt 2 • g (X ω)
  have hcomp := tendsto_walkCompacts_continuous e (fun n => (T n ω).increments)
    (fun n => B (T n ω).size) (fun n => (T n ω).isTreeExcursion_increments)
    (fun n => hBpos _) (heq ▸ hω.2) hclockω hreg.1 hloop hmin
  have hplane := Proposition3_5.tendsto_plane_hausdorffDist hcomp
  have hto : toPlane (continuousCompacts e) = chordUnion (minimalityChordRelation (X ω)) := by
    rw [toPlane, coe_continuousCompacts,
      Proposition3_5.image_codedSet_eq_chordUnion (continuousChordRelation_refl e)]
    have hrel : minimalityChordRelation (X ω) = continuousChordRelation e := by
      rw [heq]
      exact Proofs.BrownianCompacts.minimalityChordRelation_ofContinuous e
    rw [hrel]
  rw [hto] at hplane
  apply hplane.congr'
  filter_upwards [hs, hq.eventually_ge_atTop 2] with n hn hn2
  rw [Proposition3_5.lukasiewiczDissection_eq_toPlane_walkCompacts
    (Proposition3_5.ne_leaf_of_count hn2 hn.2) hn.1]

end StableLaminations.Proofs.Numbered.Proposition3_4
