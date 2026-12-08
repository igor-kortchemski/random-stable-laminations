module

public import StableLaminations.DefsAux
public import BGW.Laminations.Cadlag

/-!
# Proof of `StableLaminations.proposition_2_9`

The closed-coded lamination is identified with the paper's raw chord union. The diagonal chords
also give the whole unit circle.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition2_9

/-- The image in the plane of a union of library chords is the corresponding raw chord union. -/
theorem image_chordUnion (E : Set (unitInterval × unitInterval)) :
    Subtype.val '' (⋃ p ∈ E, chord p.1 p.2) = StableLaminations.chordUnion E := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨p, hp, hwp⟩
  · intro hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    have hdisk := (convex_closedBall (0 : ℂ) 1).segment_subset
      (boundaryPoint p.1).2 (boundaryPoint p.2).2 hz
    exact ⟨⟨z, hdisk⟩, mem_iUnion₂.mpr ⟨p, hp, hz⟩, rfl⟩

private theorem norm_eq_one_iff_mem_range_boundaryPoint (z : ClosedDisk) :
    ‖(z : ℂ)‖ = 1 ↔ z ∈ Set.range boundaryPoint := by
  constructor
  · intro hz
    let a := Complex.arg (z : ℂ)
    have harg : Complex.exp ((a : ℂ) * Complex.I) = z := by
      simpa [a, hz] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    have ha₁ : a ≤ Real.pi := Complex.arg_le_pi _
    have ha₀ : -Real.pi < a := Complex.neg_pi_lt_arg _
    let b := if a ≤ 0 then a else a - 2 * Real.pi
    have hb : -2 * Real.pi ≤ b ∧ b ≤ 0 := by
      dsimp [b]
      split <;> constructor <;> linarith [Real.pi_pos]
    have hd : 0 < 2 * Real.pi := by positivity
    let u : unitInterval := ⟨-b / (2 * Real.pi), div_nonneg (by linarith) hd.le,
      (div_le_one hd).mpr (by linarith)⟩
    refine ⟨u, Subtype.ext ?_⟩
    change Complex.exp (-2 * Real.pi * Complex.I * (u : ℝ)) = _
    have hu : (-2 * Real.pi * (u : ℝ) : ℝ) = b := by
      change -2 * Real.pi * (-b / (2 * Real.pi)) = b
      field_simp
    have hcast : -2 * (Real.pi : ℂ) * Complex.I * (u : ℝ) = (b : ℂ) * Complex.I := by
      rw [← hu]
      push_cast
      ring
    rw [hcast]
    by_cases h : a ≤ 0
    · simpa [b, h] using harg
    · rw [show b = a - 2 * Real.pi by simp [b, h]]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      exact harg
  · rintro ⟨u, rfl⟩
    rw [boundaryPoint, Complex.norm_exp]
    simp

/-- **Proposition 2.9.** Under the standing assumptions and (H1)–(H4), `L(Z)`, the union of the
chords `[e^{-2iπs}, e^{-2iπt}]` over `s ≃^Z t`, is closed (it is the compact `cadlagCompacts Z`), is
a geodesic lamination, and contains the unit circle. -/
theorem main (Z : D 1 ℝ) (hZ : IsCodingPath Z) (h1 : DistinctIntervalMinima Z)
    (h2 : DropsAfterPositiveJump Z) (h3 : DropsBeforePositiveJump Z)
    (h4 : JumpsBeforeLocalMinimum Z) :
    toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) ∧
      IsGeodesicLamination (cadlagCompacts Z) ∧
      Metric.sphere (0 : ℂ) 1 ⊆ chordUnion (cadlagChordRelation Z) := by
  obtain ⟨hZ0, hZ1, hjump, hpos⟩ := hZ
  have hraw : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z) :=
    coe_cadlagCompacts Z hZ0 hZ1 hpos hjump h1 h2 h3 h4
  have hcode : codedSet (cadlagChordRelation Z) =
      ⋃ p ∈ cadlagChordRelation Z, chord p.1 p.2 := by
    apply Subset.antisymm
    · intro w hw
      rcases hw with hw | hw
      · exact mem_iUnion₂.mpr ⟨(0, 0), cadlagChordRelation_refl Z 0, hw⟩
      · exact hw
    · exact Set.subset_union_right
  refine ⟨?_, isGeodesicLamination_cadlagCompacts Z hjump, ?_⟩
  · calc
      toPlane (cadlagCompacts Z) =
          Subtype.val '' codedSet (cadlagChordRelation Z) := congrArg (Set.image Subtype.val) hraw
      _ = Subtype.val '' (⋃ p ∈ cadlagChordRelation Z, chord p.1 p.2) :=
        congrArg (Set.image Subtype.val) hcode
      _ = chordUnion (cadlagChordRelation Z) := image_chordUnion _
  · intro z hz
    have hznorm : ‖z‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz
    let w : ClosedDisk := ⟨z, by
      rw [Metric.mem_closedBall, dist_zero_right, hznorm]⟩
    obtain ⟨t, ht⟩ := (norm_eq_one_iff_mem_range_boundaryPoint w).mp hznorm
    refine mem_iUnion₂.mpr ⟨(t, t), cadlagChordRelation_refl Z t, ?_⟩
    have hzt : z = (boundaryPoint t : ℂ) := congrArg Subtype.val ht.symm
    rw [hzt]
    exact left_mem_segment ℝ _ _

end StableLaminations.Proofs.Numbered.Proposition2_9
