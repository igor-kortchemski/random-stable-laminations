module

public import StableLaminations.DefsAux
public import BGW.Laminations.Cadlag

/-!
# Proof of `StableLaminations.definition_2_7`

The paper's subtype infimum and the library's real infimum are identified after showing that the
hitting set is nonempty. At time zero, the càdlàg left-limit convention gives `leftLim Z 0 = Z 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition2_7

private theorem isFirstReturn_iff_paper (Z : D 1 ℝ) (hZ0 : Z 0 = 0) {s t : unitInterval} :
    IsFirstReturn Z s t ↔
      s < t ∧
        (∃ u : unitInterval, s < u ∧
          Z u ≤ if s = 0 then 0 else Function.leftLim Z s) ∧
        t = sInf {u : unitInterval | s < u ∧
          Z u ≤ if s = 0 then 0 else Function.leftLim Z s} := by
  have hleft : (if s = 0 then 0 else Function.leftLim Z s) = Function.leftLim Z s := by
    split_ifs with hs
    · subst s
      rw [leftLim_eq_of_isBot (fun b : unitInterval => b.2.1), hZ0]
    · rfl
  rw [hleft]
  let A : Set unitInterval := {u : unitInterval | s < u ∧ Z u ≤ Function.leftLim Z s}
  change IsFirstReturn Z s t ↔
    s < t ∧ (∃ u : unitInterval, u ∈ A) ∧ t = sInf A
  constructor
  · rintro ⟨hst, ht⟩
    have htpos : (0 : ℝ) < t := by
      exact_mod_cast (bot_le.trans_lt hst : (0 : unitInterval) < t)
    have hA : A.Nonempty := by
      by_contra h
      have hempty : (Subtype.val '' A : Set ℝ) = ∅ := by
        rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty]
      rw [hempty, Real.sInf_empty] at ht
      linarith
    refine ⟨hst, hA, ?_⟩
    apply Subtype.ext
    rw [Set.Icc.coe_sInf zero_le_one hA]
    exact ht
  · rintro ⟨hst, ⟨u, hu⟩, ht⟩
    have hA : A.Nonempty := ⟨u, hu⟩
    refine ⟨hst, ?_⟩
    change (t : ℝ) = sInf (Subtype.val '' A : Set ℝ)
    rw [← Set.Icc.coe_sInf zero_le_one hA]
    exact congrArg Subtype.val ht

/-- Definition 2.7: the càdlàg chord relation in the paper's infimum form. -/
theorem main (Z : D 1 ℝ) (hZ0 : Z 0 = 0) :
    let Zm : unitInterval → ℝ := fun s => if s = 0 then 0 else Function.leftLim Z s
    let R : unitInterval → unitInterval → Prop := fun s t =>
      s < t ∧ (∃ u : unitInterval, s < u ∧ Z u ≤ Zm s) ∧
        t = sInf {u : unitInterval | s < u ∧ Z u ≤ Zm s}
    cadlagChordRelation Z = {p | p.1 = p.2 ∨ R p.1 p.2 ∨ R p.2 p.1} := by
  dsimp only
  ext ⟨s, t⟩
  simp only [Set.mem_ofPred_eq]
  change (s = t ∨ IsFirstReturn Z s t ∨ IsFirstReturn Z t s) ↔ _
  rw [isFirstReturn_iff_paper Z hZ0, isFirstReturn_iff_paper Z hZ0]

end StableLaminations.Proofs.Numbered.Definition2_7
