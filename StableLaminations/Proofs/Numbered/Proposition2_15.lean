module

public import StableLaminations.Proofs.Numbered.Proposition2_9
public import BGW.Laminations.CadlagApproximation
public import BGW.Laminations.DecoratedFaces
public import BGW.StableTrees.StableExcursionPathRegularity

/-!
# Proof of `StableLaminations.proposition_2_15`

Jump-generated first-return chords are dense in all first-return chords. The diagonal chords in
the library's jump relation are approximated using density of jump times.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition2_15

private theorem isFirstReturn_right_unique (Z : D 1 ℝ) {s t u : unitInterval}
    (ht : IsFirstReturn Z s t) (hu : IsFirstReturn Z s u) : t = u :=
  Subtype.ext (ht.2.trans hu.2.symm)

private theorem mem_jumpReturnPairs_iff (Z : D 1 ℝ) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {s t : unitInterval}
    (hs : 0 < pathJump Z s) :
    (s, t) ∈ jumpReturnPairs Z ↔ IsFirstReturn Z s t := by
  have hbase : IsFirstReturn Z s (jumpLabelPoint Z s 1) :=
    isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hs
  have hlevel : jumpLabelPoint Z s 1 =
      sInf {u : unitInterval | s ≤ u ∧ Z u = Function.leftLim Z s} := by
    simpa using jumpLabelPoint_eq_sInf_level Z hZ1 hZpos hjump s 1
  constructor
  · intro hst
    have heq : jumpLabelPoint Z s 1 = t := hlevel.trans hst.2.2.symm
    rwa [← heq]
  · intro hst
    have heq : jumpLabelPoint Z s 1 = t :=
      isFirstReturn_right_unique Z hbase hst
    exact ⟨hst.1, hs, heq ▸ hlevel⟩

private noncomputable def planeChordPoint (p : unitInterval × unitInterval)
    (u : unitInterval) : ℂ :=
  (1 - (u : ℝ)) • (boundaryPoint p.1 : ℂ) + (u : ℝ) • (boundaryPoint p.2 : ℂ)

private theorem continuous_planeChordPoint :
    Continuous (fun x : (unitInterval × unitInterval) × unitInterval =>
      planeChordPoint x.1 x.2) := by
  unfold planeChordPoint boundaryPoint
  fun_prop

private theorem mem_closure_chordUnion_of_mem_closure_relation
    {E : Set (unitInterval × unitInterval)} {p : unitInterval × unitInterval}
    (hp : p ∈ closure E) {z : ℂ}
    (hz : z ∈ segment ℝ (circlePoint p.1) (circlePoint p.2)) :
    z ∈ closure (chordUnion E) := by
  obtain ⟨ps, hps, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  rw [segment_eq_image] at hz
  obtain ⟨u, hu, hzu⟩ := hz
  let v : unitInterval := ⟨u, hu.1, hu.2⟩
  have hzu' : z = planeChordPoint p v := hzu.symm
  have hlim' := continuous_planeChordPoint.continuousAt.tendsto.comp
    (hlim.prodMk_nhds (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)))
  rw [hzu']
  apply isClosed_closure.mem_of_tendsto hlim'
  filter_upwards [] with n
  apply subset_closure
  refine mem_iUnion₂.mpr ⟨ps n, hps n, ?_⟩
  change planeChordPoint (ps n) v ∈ segment ℝ (circlePoint (ps n).1) (circlePoint (ps n).2)
  exact ⟨1 - u, u, sub_nonneg.mpr hu.2, hu.1, sub_add_cancel _ _, rfl⟩

private theorem diagonal_mem_closure_chordUnion (Z : D 1 ℝ) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (s : unitInterval) {z : ℂ} (hz : z ∈ segment ℝ (circlePoint s) (circlePoint s)) :
    z ∈ closure (chordUnion (jumpReturnPairs Z)) := by
  rw [segment_same] at hz
  subst z
  have hs : s ∈ closure {t | pathJump Z t ≠ 0} := by
    rw [hdense.closure_eq]
    exact mem_univ s
  obtain ⟨ss, hss, hlim⟩ := mem_closure_iff_seq_limit.mp hs
  have hsjump (n : ℕ) : 0 < pathJump Z (ss n) :=
    lt_of_le_of_ne (sub_nonneg.mpr (hjump _)) (Ne.symm (hss n))
  have hpair (n : ℕ) :
      (ss n, jumpLabelPoint Z (ss n) 1) ∈ jumpReturnPairs Z :=
    (mem_jumpReturnPairs_iff Z hZ1 hZpos hjump (hsjump n)).mpr
      (isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos (hsjump n))
  have hbcont : Continuous (fun t : unitInterval => (boundaryPoint t : ℂ)) := by
    unfold boundaryPoint
    fun_prop
  have hlim' := hbcont.continuousAt.tendsto.comp hlim
  change (boundaryPoint s : ℂ) ∈ closure (chordUnion (jumpReturnPairs Z))
  apply isClosed_closure.mem_of_tendsto hlim'
  filter_upwards [] with n
  apply subset_closure
  exact mem_iUnion₂.mpr
    ⟨(ss n, jumpLabelPoint Z (ss n) 1), hpair n, left_mem_segment ℝ _ _⟩

/-- **Proposition 2.15.** Almost surely, `L(X^exc)` is the closure of the union of the chords
`[e^{-2iπs}, e^{-2iπt}]` over `(s, t) ∈ E_1`. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      chordUnion (cadlagChordRelation Z) = closure (chordUnion (jumpReturnPairs Z)) := by
  filter_upwards [levyExcLaw_endpoints_pos ⟨hθ.1, hθ.2.le⟩,
    ae_leftLim_le_levyExcLaw ⟨hθ.1, hθ.2.le⟩,
    ae_stableLaminationRegularity_levyExcLaw hθ] with Z hEnd hjump hreg
  obtain ⟨hZ0, hZpos, hZ1, _⟩ := hEnd
  obtain ⟨hdense, h1, h2, h3, h4⟩ := hreg
  have hrelation : closure (jumpCadlagChordRelation Z) = cadlagChordRelation Z :=
    closure_jumpCadlagChordRelation Z hZ0 hZ1 hZpos hjump hdense h1 h2 h3 h4
  have hEJ : jumpReturnPairs Z ⊆ jumpCadlagChordRelation Z := by
    intro p hp
    exact Or.inr (Or.inl ⟨hp.2.1,
      (mem_jumpReturnPairs_iff Z hZ1 hZpos hjump hp.2.1).mp hp⟩)
  have hJclosure : chordUnion (jumpCadlagChordRelation Z) ⊆
      closure (chordUnion (jumpReturnPairs Z)) := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    rcases hp with hdiag | hforward | hbackward
    · rcases p with ⟨s, t⟩
      dsimp at hdiag hz
      subst t
      exact diagonal_mem_closure_chordUnion Z hZ1 hZpos hjump hdense s hz
    · have hpE : p ∈ jumpReturnPairs Z :=
        (mem_jumpReturnPairs_iff Z hZ1 hZpos hjump hforward.1).mpr hforward.2
      exact subset_closure (mem_iUnion₂.mpr ⟨p, hpE, hz⟩)
    · have hpE : (p.2, p.1) ∈ jumpReturnPairs Z :=
        (mem_jumpReturnPairs_iff Z hZ1 hZpos hjump hbackward.1).mpr hbackward.2
      apply subset_closure
      refine mem_iUnion₂.mpr ⟨(p.2, p.1), hpE, ?_⟩
      rw [segment_symm]
      exact hz
  have hclosed : IsClosed (chordUnion (cadlagChordRelation Z)) := by
    have h := Proposition2_9.main Z ⟨hZ0, hZ1, hjump, hZpos⟩ h1 h2 h3 h4
    rw [← h.1]
    exact ((cadlagCompacts Z).isCompact.image continuous_subtype_val).isClosed
  apply Subset.antisymm
  · intro z hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    have hp' : p ∈ closure (jumpCadlagChordRelation Z) := by rwa [hrelation]
    have hz' := mem_closure_chordUnion_of_mem_closure_relation hp' hz
    exact closure_minimal hJclosure isClosed_closure hz'
  · apply closure_minimal _ hclosed
    intro z hz
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨p, jumpCadlagChordRelation_subset Z (hEJ hp), hz⟩

end StableLaminations.Proofs.Numbered.Proposition2_15
