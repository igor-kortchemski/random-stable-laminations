module

public import StableLaminations.DefsAux
public import BGW.StableTrees.StraddlingExcursionLaw
public import BGW.StableTrees.ExcursionGaps

/-!
# Proof of `StableLaminations.proposition_2_1`

The normalized straddling excursion has the stated law and almost sure path formula in the library.
The source descriptions of its start and end identify the times `g₁` and `d₁`; on the unit interval
the stopped clock in the path formula is the unstopped affine clock.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition2_1

/-- Proposition 2.1: Chaumont's normalized straddling excursion and its law. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    (∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      let g₁ : ℝ≥0 := sSup {s : ℝ≥0 | s ≤ 1 ∧ f.1 s = runningInfLoc f s}
      let d₁ : ℝ≥0 := sInf {s : ℝ≥0 | 1 < s ∧ f.1 s = runningInfLoc f s}
      ∀ s : unitInterval,
        (excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f)) : D 1 ℝ) s =
          ((d₁ : ℝ) - g₁) ^ (-1 / θ) * (f.1 (g₁ + (d₁ - g₁) * ⟨(s : ℝ), s.2.1⟩) - f.1 g₁)) ∧
      Measure.map (fun f => (excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f)) :
          D 1 ℝ)) (stableLocalLaw θ : Measure DLoc) = (levyExcLaw θ : Measure (D 1 ℝ)) := by
  constructor
  · filter_upwards [BGW.StableTrees.ae_straddleStart_eq_sSup hθ (t := 1) zero_lt_one,
      BGW.StableTrees.ae_straddleEnd_eq_sInf hθ (t := 1) zero_lt_one,
      BGW.StableTrees.ae_straddle_spec hθ (t := 1) zero_lt_one,
      BGW.StableTrees.ae_normalize_straddling_path hθ (t := 1) zero_lt_one]
      with f hg hd hs hp
    dsimp only
    intro s
    rw [← hg, ← hd]
    change (normalizeExc θ (straddlingExcursion 1 f)).path.1 ⟨(s : ℝ), s.2.1⟩ = _
    have hgd : straddleStart 1 f ≤ straddleEnd 1 f :=
      (hs.2.1.trans hs.2.2.1).le
    have hs1 : (⟨(s : ℝ), s.2.1⟩ : ℝ≥0) ≤ 1 := by
      exact_mod_cast s.2.2
    have hle : straddleStart 1 f +
        (straddleEnd 1 f - straddleStart 1 f) * ⟨(s : ℝ), s.2.1⟩ ≤ straddleEnd 1 f := by
      calc
        _ ≤ straddleStart 1 f + (straddleEnd 1 f - straddleStart 1 f) * 1 :=
          add_le_add_right (mul_le_mul_right hs1 (straddleEnd 1 f - straddleStart 1 f)) _
        _ = straddleEnd 1 f := by simp [add_tsub_cancel_of_le hgd]
    simpa only [straddleLife, min_eq_left hle, neg_div] using
      (hp ⟨(s : ℝ), s.2.1⟩)
  · exact BGW.StableTrees.map_straddling_restrict_eq_levyExcLaw hθ zero_lt_one

end StableLaminations.Proofs.Numbered.Proposition2_1
