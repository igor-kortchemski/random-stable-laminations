module

public import StableLaminations.Defs
import StableLaminations.Proofs.ChordLemma
import BGW.Laminations.ConditionedDissectionBrownianAux
import BGW.Laminations.ContinuousCodingClosed

/-!
# Proof of Theorem 5.1 (dimension of `A`)

The statement itself is frozen in `StableLaminations.Statements`
(`StableLaminations.theorem_5_1_endpoints`), whose proof refers to `main` below.

The library computes, almost surely, the Hausdorff dimension `1 - 1/θ` of the geometric
chord-endpoint set `boundaryPoint '' laminationEndpointTimes L` of the stable lamination
(`ae_stableLaminationEndpoints_dimH`), and the dimension `2 - 1/θ < 2` of the lamination itself
(`ae_stableLamination_dimH`), both under `stableLaminationLaw θ`, the image of `levyExcLaw θ` by
`cadlagCompacts`. We pull them back to the excursion and show that, almost surely, the coded set
`A = codedEndpoints (cadlagChordRelation Z)` is the image in `ℂ` of the geometric endpoint set
(`ChordLemma.codedEndpoints_eq_image`):

* for `1 < θ < 2`, the first-return relation is a.s. closed and noncrossing, and its coded set is
  the compact lamination (Propositions 2.9 and 2.10);
* for `θ = 2`, the excursion is a.s. continuous with distinct interior local minima; the compact is
  coded by the closed noncrossing minimality relation, whose endpoints are first-return endpoints
  (`ChordLemma.codedEndpoints_cadlag_eq_minimality`).

The dimension is then transferred through the isometric inclusion of the closed disk in `ℂ`.
-/

public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations.Proofs.Theorem5_1Endpoints

/-- Almost surely, the coded endpoint set is the image in `ℂ` of the geometric chord-endpoint set
of the coded compact lamination, provided this compact has dimension below two. -/
theorem ae_codedEndpoints_eq_image {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (cadlagCompacts Z : Set ClosedDisk) < 2 →
        codedEndpoints (cadlagChordRelation Z) =
          Subtype.val '' (boundaryPoint '' laminationEndpointTimes (cadlagCompacts Z)) := by
  rcases lt_or_eq_of_le hθ.2 with h | h
  · filter_upwards [levyExcLaw_endpoints_pos hθ, ae_leftLim_le_levyExcLaw hθ,
      ae_stableLaminationRegularity_levyExcLaw ⟨hθ.1, h⟩] with Z ⟨hZ0, hpos, hZ1, _⟩ hj
        ⟨_, hmin, hafter, hbefore, hlocal⟩ hdim
    exact ChordLemma.codedEndpoints_eq_image (K := cadlagChordRelation Z)
      (cadlagChordRelation_refl Z) (fun s t hst => (cadlagChordRelation_symm Z).1 hst)
      (isClosed_cadlagChordRelation Z hZ0 hZ1 hpos hj hmin hafter hbefore hlocal)
      (nonCrossingFamily_cadlagChordRelation Z hj)
      (coe_cadlagCompacts Z hZ0 hZ1 hpos hj hmin hafter hbefore hlocal) hdim subset_rfl
  · subst h
    obtain ⟨g, -, -, hg⟩ := BGW.Laminations.ConditionedDissection.exists_brownian_path_section
    filter_upwards [hg, levyExcLaw_endpoints_pos hθ] with Z hZ hEnd hdim
    obtain ⟨hZf, hreg, hloop, hmin0⟩ := hZ
    let f : C(unitInterval, ℝ) := Real.sqrt 2 • g Z
    have hf (t : unitInterval) : Z t = f t := congrArg (fun X : D 1 ℝ => X t) hZf
    have hf0 : f 0 = 0 := (hf 0).symm.trans hEnd.1
    have hf1 : f 1 = 0 := (hf 1).symm.trans hEnd.2.2.1
    have hpos (t : unitInterval) (ht : 0 < t) (ht1 : t < 1) : 0 < f t := by
      rw [← hf]
      exact hEnd.2.1 t ht ht1
    have hcomp : cadlagCompacts Z = continuousCompacts f := by
      rw [hZf]
      exact cadlagCompacts_ofContinuous_of_regular f hreg.1 hloop hmin0
    have hcoe : (codedCompactsOfRelation (cadlagChordRelation Z) : Set ClosedDisk) =
        codedSet (continuousChordRelation f) := by
      change (cadlagCompacts Z : Set ClosedDisk) = _
      rw [hcomp, coe_continuousCompacts]
    have hsub : codedEndpoints (continuousChordRelation f) ⊆
        codedEndpoints (cadlagChordRelation Z) := by
      rw [ChordLemma.codedEndpoints_cadlag_eq_minimality hf hf0 hf1 hpos hreg.1]
      exact ChordLemma.codedEndpoints_mono (ChordLemma.continuousChordRelation_subset_minimality hf)
    exact ChordLemma.codedEndpoints_eq_image (K := cadlagChordRelation Z)
      (continuousChordRelation_refl f) (fun s t hst => (continuousChordRelation_symm f).1 hst)
      (BrownianAux.isClosed_continuousChordRelation f)
      (nonCrossingFamily_continuousChordRelation f hreg.1) hcoe hdim hsub

/-- **Theorem 5.1**, endpoints: `dim A = 1 - 1/θ`. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (codedEndpoints (cadlagChordRelation Z)) = ENNReal.ofReal (1 - 1 / θ) := by
  have hA : AEMeasurable cadlagCompacts (levyExcLaw θ : Measure (D 1 ℝ)) := by
    rcases lt_or_eq_of_le hθ.2 with h | h
    · exact aemeasurable_cadlagCompacts_levyExcLaw ⟨hθ.1, h⟩
    · subst h
      exact aemeasurable_cadlagCompacts_levyExcLaw_two
  have hgeom : ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      dimH (boundaryPoint '' laminationEndpointTimes (cadlagCompacts Z)) =
          ENNReal.ofReal (1 - 1 / θ) ∧
        dimH (cadlagCompacts Z : Set ClosedDisk) = ENNReal.ofReal (2 - 1 / θ) := by
    have h := (ae_stableLaminationEndpoints_dimH hθ).and (ae_stableLamination_dimH hθ)
    rw [stableLaminationLaw, ProbabilityMeasure.toMeasure_map] at h
    exact ae_of_ae_map hA h
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hlt : ENNReal.ofReal (2 - 1 / θ) < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [one_div_pos.mpr hθ0])
  filter_upwards [hgeom, ae_codedEndpoints_eq_image hθ] with Z hZ hZEq
  have hdim : dimH (cadlagCompacts Z : Set ClosedDisk) < 2 := by
    rw [hZ.2]
    exact hlt
  rw [hZEq hdim, isometry_subtype_coe.dimH_image]
  exact hZ.1

end StableLaminations.Proofs.Theorem5_1Endpoints
