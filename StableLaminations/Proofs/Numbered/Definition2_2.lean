module

public import StableLaminations.DefsAux
public import BGW.Laminations.ChordCrossing
public import BGW.Laminations.StableDimensionAuxFaces

/-!
# Proof of `StableLaminations.definition_2_2`

The library codes a lamination by the closure of a noncrossing chord family.  Compactness identifies
that closure with the union of the chords parametrized by the closure of the family.  We also
translate between disjoint open chords and the paper's formulation using intersections of closed
segments.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition2_2

/-- Coercion of a library chord to the complex plane is the corresponding paper chord. -/
public theorem image_chord (p : unitInterval × unitInterval) :
    Subtype.val '' chord p.1 p.2 = paperLeaf p := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    have hx' : x ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset
        (boundaryPoint p.1).property (boundaryPoint p.2).property hx
    exact ⟨⟨x, hx'⟩, hx, rfl⟩

/-- The paper's two compatibility definitions agree. -/
public theorem nonCrossingPair_iff_paperCompatible (p q : unitInterval × unitInterval) :
    NonCrossingPair p q ↔ paperCompatible p q := by
  constructor
  · intro h
    rcases h with heq | hdisj
    · left
      rw [← image_chord p, ← image_chord q, heq]
    · right
      intro x hx
      by_contra hcommon
      have hxnorm_of_p (hp : x ∈ paperEnds p) : ‖x‖ = 1 := by
        rcases hp with hp | hp
        · rw [hp]
          exact BrownianAux.norm_boundaryPoint p.1
        · rw [Set.mem_singleton_iff.mp hp]
          exact BrownianAux.norm_boundaryPoint p.2
      have hxnorm_of_q (hq : x ∈ paperEnds q) : ‖x‖ = 1 := by
        rcases hq with hq | hq
        · rw [hq]
          exact BrownianAux.norm_boundaryPoint q.1
        · rw [Set.mem_singleton_iff.mp hq]
          exact BrownianAux.norm_boundaryPoint q.2
      have hxP : x ∉ paperEnds p := by
        intro hp
        have hnorm := hxnorm_of_p hp
        have hq : x ∈ paperEnds q := by
          rcases BrownianAux.endpoint_mem_segment_of_norm_one
            (BrownianAux.norm_boundaryPoint q.1) (BrownianAux.norm_boundaryPoint q.2)
            hnorm hx.2 with h | h
          · exact Or.inl h
          · exact Or.inr (Set.mem_singleton_iff.mpr h)
        exact hcommon ⟨hp, hq⟩
      have hxQ : x ∉ paperEnds q := by
        intro hq
        have hnorm := hxnorm_of_q hq
        have hp : x ∈ paperEnds p := by
          rcases BrownianAux.endpoint_mem_segment_of_norm_one
            (BrownianAux.norm_boundaryPoint p.1) (BrownianAux.norm_boundaryPoint p.2)
            hnorm hx.1 with h | h
          · exact Or.inl h
          · exact Or.inr (Set.mem_singleton_iff.mpr h)
        exact hcommon ⟨hp, hq⟩
      have hp_open : x ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) := by
        apply mem_openSegment_of_ne_left_right
        · simpa [paperEnds] using fun h => hxP (Or.inl h.symm)
        · simpa [paperEnds] using fun h => hxP (Or.inr (Set.mem_singleton_iff.mpr h.symm))
        · exact hx.1
      have hq_open : x ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) := by
        apply mem_openSegment_of_ne_left_right
        · simpa [paperEnds] using fun h => hxQ (Or.inl h.symm)
        · simpa [paperEnds] using fun h => hxQ (Or.inr (Set.mem_singleton_iff.mpr h.symm))
        · exact hx.2
      have hxball : x ∈ Metric.closedBall (0 : ℂ) 1 :=
        (convex_closedBall (0 : ℂ) 1).segment_subset
          (boundaryPoint p.1).property (boundaryPoint p.2).property hx.1
      have hp_open' : (⟨x, hxball⟩ : ClosedDisk) ∈ openChord p.1 p.2 := hp_open
      have hq_open' : (⟨x, hxball⟩ : ClosedDisk) ∈ openChord q.1 q.2 := hq_open
      exact Set.disjoint_left.mp hdisj hp_open' hq_open'
  · intro h
    by_cases hp : boundaryPoint p.1 = boundaryPoint p.2
    · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq hp q
    by_cases heq : chord p.1 p.2 = chord q.1 q.2
    · exact Or.inl heq
    right
    rw [Set.disjoint_left]
    intro z hzp hzq
    have hleaf : paperLeaf p ≠ paperLeaf q := by
      intro hleaf
      apply heq
      apply Set.ext
      intro w
      change (w : ℂ) ∈ paperLeaf p ↔ (w : ℂ) ∈ paperLeaf q
      rw [hleaf]
    have hcross := h.resolve_left hleaf
    have hmem := hcross ⟨openSegment_subset_segment ℝ _ _ hzp,
      openSegment_subset_segment ℝ _ _ hzq⟩
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      rcases hmem.1 with h | h
      · rw [h]
        exact BrownianAux.norm_boundaryPoint p.1
      · rw [Set.mem_singleton_iff.mp h]
        exact BrownianAux.norm_boundaryPoint p.2
    have hlt := StableLaminationDimension.norm_lt_of_mem_openChord hp hzp
    rw [hnorm] at hlt
    exact lt_irrefl 1 hlt

/-- Copied from random-trees-lean, BGW/Laminations/Basic.lean (private there). -/
private noncomputable def closureChordPoint
    (x : (unitInterval × unitInterval) × unitInterval) : ClosedDisk :=
  ⟨(1 - (x.2 : ℝ)) • (boundaryPoint x.1.1 : ℂ) + (x.2 : ℝ) •
      (boundaryPoint x.1.2 : ℂ),
    (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint x.1.1).property
      (boundaryPoint x.1.2).property ⟨1 - x.2, x.2, sub_nonneg.mpr x.2.2.2,
        x.2.2.1, sub_add_cancel _ _, rfl⟩⟩

/-- Copied from random-trees-lean, BGW/Laminations/Basic.lean (private there). -/
private theorem continuous_closureChordPoint : Continuous closureChordPoint := by
  unfold closureChordPoint
  fun_prop

/-- Copied from random-trees-lean, BGW/Laminations/Basic.lean (private there). -/
private noncomputable def closureCompactCoded
    (E : NonemptyCompacts (unitInterval × unitInterval)) : NonemptyCompacts ClosedDisk :=
  (E ×ˢ (⊤ : NonemptyCompacts unitInterval)).map closureChordPoint continuous_closureChordPoint

/-- Copied from random-trees-lean, BGW/Laminations/Basic.lean (private there). -/
private theorem coe_closureCompactCoded (E : NonemptyCompacts (unitInterval × unitInterval)) :
    (closureCompactCoded E : Set ClosedDisk) = ⋃ p ∈ E, chord p.1 p.2 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hp : x.1 ∈ (E : Set (unitInterval × unitInterval)) := hx.1
    apply Set.mem_iUnion.mpr
    refine ⟨x.1, Set.mem_iUnion.mpr ⟨hp, ?_⟩⟩
    exact ⟨1 - x.2, x.2, sub_nonneg.mpr x.2.2.2, x.2.2.1,
      sub_add_cancel _ _, rfl⟩
  · intro hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨p, hz⟩ := hz
    obtain ⟨hp, hz⟩ := hz
    change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
    rw [segment_eq_image] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hz' : z = closureChordPoint (p, ⟨u, hu0, hu1⟩) := Subtype.ext hzu.symm
    subst z
    refine ⟨((p, ⟨u, hu0, hu1⟩) : (unitInterval × unitInterval) × unitInterval), ?_, ?_⟩
    · exact ⟨hp, Set.mem_univ _⟩
    · rfl

/-- Copied from random-trees-lean, BGW/Laminations/Basic.lean (private there). -/
private noncomputable def closureCompactOfFamily {E : Set (unitInterval × unitInterval)}
    (hE : E.Nonempty) : NonemptyCompacts (unitInterval × unitInterval) where
  carrier := closure E
  isCompact' := isClosed_closure.isCompact
  nonempty' := hE.closure

/-- Copied from random-trees-lean, BGW/Laminations/Basic.lean (private there). -/
private theorem closure_chord_union {E : Set (unitInterval × unitInterval)}
    (hE : E.Nonempty) :
    closure (⋃ p ∈ E, chord p.1 p.2) = ⋃ p ∈ closure E, chord p.1 p.2 := by
  apply Eq.trans ?_ (coe_closureCompactCoded (closureCompactOfFamily hE))
  apply subset_antisymm
  · apply closure_minimal _ (closureCompactCoded (closureCompactOfFamily hE)).isCompact.isClosed
    rw [coe_closureCompactCoded]
    intro z hz
    obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨subset_closure hp, hz⟩⟩
  · rw [coe_closureCompactCoded]
    apply iUnion₂_subset
    intro p hp z hz
    obtain ⟨ps, hps, hlim⟩ := mem_closure_iff_seq_limit.mp hp
    change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
    rw [segment_eq_image] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    let u' : unitInterval := ⟨u, hu0, hu1⟩
    have hz' : z = closureChordPoint (p, u') := Subtype.ext hzu.symm
    subst z
    have hlim' : Tendsto (fun n => closureChordPoint (ps n, u')) atTop
        (𝓝 (closureChordPoint (p, u'))) := continuous_closureChordPoint.continuousAt.tendsto.comp
      (hlim.prodMk_nhds tendsto_const_nhds)
    apply mem_closure_of_tendsto hlim'
    filter_upwards [] with n
    apply Set.mem_iUnion.mpr
    refine ⟨ps n, Set.mem_iUnion.mpr ⟨hps n, ?_⟩⟩
    exact ⟨1 - u', u', sub_nonneg.mpr u'.2.2, u'.2.1, sub_add_cancel _ _, rfl⟩

/-- Noncrossing passes to limits of parametrized chord families. -/
private theorem nonCrossingFamily_closure' {E : Set (unitInterval × unitInterval)}
    (hE : NonCrossingFamily E) : NonCrossingFamily (closure E) := by
  intro p hp q hq
  obtain ⟨ps, hps, hp⟩ := mem_closure_iff_seq_limit.mp hp
  obtain ⟨qs, hqs, hq⟩ := mem_closure_iff_seq_limit.mp hq
  exact NonCrossingPair.of_tendsto hp hq fun n => hE (ps n) (hps n) (qs n) (hqs n)

/-- A family of complex circle chords can be parametrized by boundary times. -/
public theorem exists_boundaryPoint_coe {x : ℂ} (hx : ‖x‖ = 1) :
    ∃ t : unitInterval, (boundaryPoint t : ℂ) = x := by
  let a := Complex.arg x
  have harg : Complex.exp ((a : ℂ) * Complex.I) = x := by
    simpa [a, hx] using Complex.norm_mul_exp_arg_mul_I x
  have ha₁ : a ≤ Real.pi := Complex.arg_le_pi _
  have ha₀ : -Real.pi < a := Complex.neg_pi_lt_arg _
  let b := if a ≤ 0 then a else a - 2 * Real.pi
  have hb : -2 * Real.pi ≤ b ∧ b ≤ 0 := by
    dsimp [b]
    split <;> constructor <;> linarith [Real.pi_pos]
  have hd : 0 < 2 * Real.pi := by positivity
  let u : unitInterval := ⟨-b / (2 * Real.pi), div_nonneg (by linarith) hd.le,
    (div_le_one hd).mpr (by linarith)⟩
  refine ⟨u, ?_⟩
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

/-- **Definition 2.2**: the closed-union and closure-of-union formulations agree. -/
theorem main (K : NonemptyCompacts ClosedDisk) :
    IsGeodesicLamination K ↔
      ∃ C : Set (ℂ × ℂ), (∀ c ∈ C, ‖c.1‖ = 1 ∧ ‖c.2‖ = 1) ∧
        (∀ c ∈ C, ∀ c' ∈ C, segment ℝ c.1 c.2 ≠ segment ℝ c'.1 c'.2 →
          segment ℝ c.1 c.2 ∩ segment ℝ c'.1 c'.2 ⊆ ({c.1, c.2} : Set ℂ) ∩ {c'.1, c'.2}) ∧
        toPlane K = ⋃ c ∈ C, segment ℝ c.1 c.2 := by
  constructor
  · rintro ⟨E, hE, hK⟩
    have hne : E.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h] at hK
      simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty,
        closure_empty] at hK
      have := K.nonempty
      rw [hK] at this
      exact this.ne_empty rfl
    have hK' : (K : Set ClosedDisk) = ⋃ p ∈ closure E, chord p.1 p.2 := by
      rw [hK, closure_chord_union hne]
    let C : Set (ℂ × ℂ) :=
      (fun p : unitInterval × unitInterval => ((boundaryPoint p.1 : ℂ), boundaryPoint p.2)) ''
        closure E
    refine ⟨C, ?_, ?_, ?_⟩
    · rintro c ⟨p, hp, rfl⟩
      exact ⟨BrownianAux.norm_boundaryPoint _, BrownianAux.norm_boundaryPoint _⟩
    · rintro c ⟨p, hp, rfl⟩ c' ⟨q, hq, rfl⟩ hcross
      have hnc := nonCrossingFamily_closure' hE p hp q hq
      have hpq := (nonCrossingPair_iff_paperCompatible p q).mp hnc
      rcases hpq with heq | hsub
      · exact (hcross heq).elim
      · exact hsub
    · ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hK'] at hz
        obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
        refine Set.mem_iUnion₂.mpr ⟨((boundaryPoint p.1 : ℂ), boundaryPoint p.2),
          ⟨p, hp, rfl⟩, hz⟩
      · intro hx
        obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨p, hp, rfl⟩ := hc
        have hz : (⟨x, (convex_closedBall (0 : ℂ) 1).segment_subset
            (boundaryPoint p.1).property (boundaryPoint p.2).property hx⟩ : ClosedDisk) ∈
            ⋃ p ∈ closure E, chord p.1 p.2 := Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩
        rw [← hK'] at hz
        exact ⟨_, hz, rfl⟩
  · rintro ⟨C, hcircle, hnc, hK⟩
    let E : Set (unitInterval × unitInterval) :=
      {p | ((boundaryPoint p.1 : ℂ), (boundaryPoint p.2 : ℂ)) ∈ C}
    have hEN : NonCrossingFamily E := by
      intro p hp q hq
      apply (nonCrossingPair_iff_paperCompatible p q).mpr
      by_cases heq : paperLeaf p = paperLeaf q
      · exact Or.inl heq
      · exact Or.inr (hnc _ hp _ hq heq)
    refine ⟨E, hEN, ?_⟩
    apply Set.eq_of_subset_of_subset
    · intro z hz
      have hz' : (z : ℂ) ∈ toPlane K := ⟨z, hz, rfl⟩
      rw [hK] at hz'
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz'
      obtain ⟨s, hs⟩ := exists_boundaryPoint_coe (hcircle c hc).1
      obtain ⟨t, ht⟩ := exists_boundaryPoint_coe (hcircle c hc).2
      have hst : (s, t) ∈ E := by
        change ((boundaryPoint s : ℂ), (boundaryPoint t : ℂ)) ∈ C
        rw [hs, ht]
        exact hc
      have hzst : z ∈ chord s t := by
        change (z : ℂ) ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ)
        rw [hs, ht]
        exact hzc
      exact subset_closure (Set.mem_iUnion₂.mpr ⟨(s, t), hst, hzst⟩)
    · apply closure_minimal
      · intro z hz
        obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
        have hx : (z : ℂ) ∈ toPlane K := by
          rw [hK]
          exact Set.mem_iUnion₂.mpr ⟨_, hp, hz⟩
        obtain ⟨w, hw, hzw⟩ := hx
        exact Subtype.ext hzw ▸ hw
      · exact K.isCompact.isClosed

end StableLaminations.Proofs.Numbered.Definition2_2
