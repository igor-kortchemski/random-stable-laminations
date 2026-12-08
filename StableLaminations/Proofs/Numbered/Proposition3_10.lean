module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Lemma3_9
public import BGW.Laminations.StableDimensionAuxFaces
public import BGW.Laminations.ChordCrossing

/-!
# Proof of `StableLaminations.proposition_3_10`

Helper declarations for the proof of `StableLaminations.proposition_3_10` (Proposition 3.10). The
statement itself is frozen in `StableLaminations.StatementsAux`, whose proof refers to the
declarations of this module.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition3_10

private def lineSide (a b z : ℂ) : ℝ :=
  (starRingEnd ℂ (b - a) * (z - a)).im

private theorem mem_halfPlaneAwayFromOne_iff (a b z : ℂ) :
    z ∈ halfPlaneAwayFromOne a b ↔ lineSide a b z * lineSide a b 1 < 0 :=
  Iff.rfl

private theorem lineSide_eq (a b z : ℂ) :
    lineSide a b z = (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re) := by
  simp only [lineSide, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

private theorem continuous_lineSide (a b : ℂ) : Continuous (lineSide a b) := by
  have h : lineSide a b = fun z : ℂ =>
      (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re) :=
    funext (lineSide_eq a b)
  rw [h]
  fun_prop

private theorem lineSide_self_left (a b : ℂ) : lineSide a b a = 0 := by
  rw [lineSide_eq]
  ring

private theorem lineSide_lineMap (a b z w : ℂ) (t : ℝ) :
    lineSide a b (AffineMap.lineMap z w t) =
      (1 - t) * lineSide a b z + t * lineSide a b w := by
  simp only [lineSide_eq, AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

-- Copied from random-trees-lean, BGW/Laminations/StableDimensionAuxFaces.lean (private there).
private theorem normSq_lineMap_boundary_aux (a b : unitInterval) (t : ℝ) :
    Complex.normSq (AffineMap.lineMap (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) t) =
      1 - t * (1 - t) * Complex.normSq ((boundaryPoint b : ℂ) - (boundaryPoint a : ℂ)) := by
  have ha : Complex.normSq (boundaryPoint a : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, BrownianAux.norm_boundaryPoint, one_pow]
  have hb : Complex.normSq (boundaryPoint b : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, BrownianAux.norm_boundaryPoint, one_pow]
  have hcalc :
      Complex.normSq (AffineMap.lineMap (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) t) =
        (1 - t) * Complex.normSq (boundaryPoint a : ℂ) +
          t * Complex.normSq (boundaryPoint b : ℂ) -
            t * (1 - t) * Complex.normSq ((boundaryPoint b : ℂ) - (boundaryPoint a : ℂ)) := by
    simp only [Complex.normSq_apply, AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.sub_re, Complex.sub_im]
    ring
  rw [hcalc, ha, hb]
  ring

private theorem mem_segment_of_lineSide_eq_zero {s t : unitInterval}
    (hp : boundaryPoint s ≠ boundaryPoint t) {z : ClosedDisk}
    (hz : lineSide (circlePoint s) (circlePoint t) (z : ℂ) = 0) :
    (z : ℂ) ∈ segment ℝ (circlePoint s) (circlePoint t) := by
  let a : ℂ := boundaryPoint s
  let b : ℂ := boundaryPoint t
  have hab : a ≠ b := fun h => hp (Subtype.ext h)
  rw [← Lemma3_9.boundaryPoint_coe s, ← Lemma3_9.boundaryPoint_coe t, lineSide_eq] at hz
  change (b.re - a.re) * ((z : ℂ).im - a.im) -
    (b.im - a.im) * ((z : ℂ).re - a.re) = 0 at hz
  have hline : ∃ u : ℝ, AffineMap.lineMap a b u = (z : ℂ) := by
    by_cases hR : b.re = a.re
    · have hI : b.im - a.im ≠ 0 := sub_ne_zero.mpr fun h => hab (Complex.ext hR h).symm
      have hZ : (z : ℂ).re = a.re := by
        rw [hR, sub_self, zero_mul, zero_sub, neg_eq_zero] at hz
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hI)
      refine ⟨((z : ℂ).im - a.im) / (b.im - a.im), ?_⟩
      apply Complex.ext <;> simp only [AffineMap.lineMap_apply_module, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      · rw [hR, hZ]
        ring
      · field_simp [hI]
        ring
    · refine ⟨((z : ℂ).re - a.re) / (b.re - a.re), ?_⟩
      have hR' := sub_ne_zero.mpr hR
      apply Complex.ext <;> simp only [AffineMap.lineMap_apply_module, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      · field_simp [hR']
        ring
      · field_simp [hR']
        linear_combination -hz
  obtain ⟨u, hu⟩ := hline
  have hn : Complex.normSq (b - a) > 0 :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm)
  have hzn : ‖(z : ℂ)‖ ≤ 1 := by
    have h := z.2
    change dist (z : ℂ) 0 ≤ 1 at h
    rwa [dist_zero_right] at h
  have hsq : Complex.normSq (z : ℂ) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hzn, norm_nonneg (z : ℂ)]
  have hrel := normSq_lineMap_boundary_aux s t u
  change Complex.normSq (AffineMap.lineMap a b u) = 1 - u * (1 - u) * _ at hrel
  rw [hu] at hrel
  have hnn : 0 ≤ u * (1 - u) := nonneg_of_mul_nonneg_left (by linarith [hsq, hrel]) hn
  change (z : ℂ) ∈ segment ℝ a b
  rw [segment_eq_image_lineMap]
  refine ⟨u, ⟨?_, ?_⟩, hu⟩
  · exact le_of_not_gt fun h => (mul_neg_of_neg_of_pos h (by linarith)).not_ge hnn
  · exact le_of_not_gt fun h => (mul_neg_of_pos_of_neg (by linarith) (by linarith)).not_ge hnn

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem lineSide_circlePoint_eq_trig (a b x : unitInterval) :
    lineSide (circlePoint a) (circlePoint b) (circlePoint x) =
      4 * Real.sin (Real.pi * ((b : ℝ) - a)) *
        Real.sin (Real.pi * ((x : ℝ) - a)) * Real.sin (Real.pi * ((b : ℝ) - x)) := by
  rw [← Lemma3_9.boundaryPoint_coe a, ← Lemma3_9.boundaryPoint_coe b,
    ← Lemma3_9.boundaryPoint_coe x, lineSide_eq]
  have ha := BrownianAux.boundaryPoint_re_im a
  have hb := BrownianAux.boundaryPoint_re_im b
  have hx := BrownianAux.boundaryPoint_re_im x
  rw [ha.1, ha.2, hb.1, hb.2, hx.1, hx.2]
  let A : ℝ := -2 * Real.pi * (a : ℝ)
  let B : ℝ := -2 * Real.pi * (b : ℝ)
  let X : ℝ := -2 * Real.pi * (x : ℝ)
  change (Real.cos B - Real.cos A) * (Real.sin X - Real.sin A) -
      (Real.sin B - Real.sin A) * (Real.cos X - Real.cos A) = _
  have hBA : Real.pi * ((b : ℝ) - a) = A / 2 - B / 2 := by
    dsimp [A, B]
    ring
  have hXA : Real.pi * ((x : ℝ) - a) = A / 2 - X / 2 := by
    dsimp [A, X]
    ring
  have hBX : Real.pi * ((b : ℝ) - x) = X / 2 - B / 2 := by
    dsimp [B, X]
    ring
  rw [hBA, hXA, hBX]
  have hsA : Real.sin A = 2 * Real.sin (A / 2) * Real.cos (A / 2) := by
    simpa only [show 2 * (A / 2) = A by ring] using Real.sin_two_mul (A / 2)
  have hsB : Real.sin B = 2 * Real.sin (B / 2) * Real.cos (B / 2) := by
    simpa only [show 2 * (B / 2) = B by ring] using Real.sin_two_mul (B / 2)
  have hsX : Real.sin X = 2 * Real.sin (X / 2) * Real.cos (X / 2) := by
    simpa only [show 2 * (X / 2) = X by ring] using Real.sin_two_mul (X / 2)
  have hcA : Real.cos A = 2 * Real.cos (A / 2) ^ 2 - 1 := by
    simpa only [show 2 * (A / 2) = A by ring] using Real.cos_two_mul (A / 2)
  have hcB : Real.cos B = 2 * Real.cos (B / 2) ^ 2 - 1 := by
    simpa only [show 2 * (B / 2) = B by ring] using Real.cos_two_mul (B / 2)
  have hcX : Real.cos X = 2 * Real.cos (X / 2) ^ 2 - 1 := by
    simpa only [show 2 * (X / 2) = X by ring] using Real.cos_two_mul (X / 2)
  simp only [Real.sin_sub]
  rw [hsA, hsB, hsX, hcA, hcB, hcX]
  ring_nf
  have hsA' : Real.cos (A / 2) ^ 2 = 1 - Real.sin (A / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (A / 2)]
  have hsB' : Real.cos (B / 2) ^ 2 = 1 - Real.sin (B / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (B / 2)]
  have hsX' : Real.cos (X / 2) ^ 2 = 1 - Real.sin (X / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (X / 2)]
  ring_nf at hsA' hsB' hsX'
  rw [hsA', hsB', hsX']
  ring

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem sin_pi_pos_aux {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos, h1])

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem sin_pi_neg_aux {x : ℝ} (h0 : -1 < x) (h1 : x < 0) :
    Real.sin (Real.pi * x) < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos h1)
    (by nlinarith [Real.pi_pos, h0])

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem lineSide_circlePoint_pos {a b x : unitInterval} (hax : a < x) (hxb : x < b)
    (hba : (b : ℝ) - a < 1) :
    0 < lineSide (circlePoint a) (circlePoint b) (circlePoint x) := by
  have hax' : (a : ℝ) < x := hax
  have hxb' : (x : ℝ) < b := hxb
  rw [lineSide_circlePoint_eq_trig]
  have h1 := sin_pi_pos_aux (x := (b : ℝ) - a) (by linarith [hax', hxb']) hba
  have h2 := sin_pi_pos_aux (x := (x : ℝ) - a) (by linarith [hax']) (by linarith [hxb', hba])
  have h3 := sin_pi_pos_aux (x := (b : ℝ) - x) (by linarith [hxb']) (by linarith [hax', hba])
  exact mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3

-- Copied from random-trees-lean, BGW/Laminations/ChordCrossing.lean (private there).
private theorem lineSide_circlePoint_neg_left {a b x : unitInterval} (hxa : x < a) (hab : a < b)
    (hbx : (b : ℝ) - x < 1) :
    lineSide (circlePoint a) (circlePoint b) (circlePoint x) < 0 := by
  have hab' : (a : ℝ) < b := hab
  have hxa' : (x : ℝ) < a := hxa
  rw [lineSide_circlePoint_eq_trig]
  have h1 := sin_pi_pos_aux (x := (b : ℝ) - a) (by linarith [hab']) (by linarith [hxa', hbx])
  have h2 := sin_pi_neg_aux (x := (x : ℝ) - a) (by linarith [hab', hbx]) (by linarith [hxa'])
  have h3 := sin_pi_pos_aux (x := (b : ℝ) - x) (by linarith [hab', hxa']) hbx
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) h1) h2) h3

-- Copied from random-trees-lean, BGW/Laminations/DecoratedFaces.lean (private there).
private theorem faceBoundary_le_leftLim_aux {Z : D 1 ℝ} {u r s : unitInterval}
    (hr : r ∈ faceBoundary Z u) (hus : u < s) (hsr : s ≤ r) :
    Z r ≤ Function.leftLim Z s := by
  let _ := nhdsLT_neBot_of_exists_lt ⟨u, hus⟩
  apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim s)
  filter_upwards [Ioo_mem_nhdsLT hus] with q hq
  rw [hr.2.2]
  exact cadlagWindowInf_le Z (t := q) ⟨hq.1.le, hq.2.le.trans (by exact_mod_cast hsr)⟩

private def IsFaceOfAux (Z : D 1 ℝ) (s : unitInterval) (U : Set ℂ) : Prop :=
  let t : unitInterval := sInf {u : unitInterval | s < u ∧ Z u = Function.leftLim Z s}
  U ∈ faces (chordUnion (cadlagChordRelation Z)) ∧
    U ⊆ halfPlaneAwayFromOne (circlePoint s) (circlePoint t) ∧
    segment ℝ (circlePoint s) (circlePoint t) ⊆ closure U

private theorem exists_canonical_face (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hcoe : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z))
    {s : unitInterval} (hs : 0 < pathJump Z s) :
    ∃ z₀ : ClosedDisk, z₀ ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) ∧
      stableFaceCircle Z z₀ = boundaryPoint '' faceBoundary Z s ∧
      IsFaceOfAux Z s
        (connectedComponentIn
          (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) (z₀ : ℂ)) := by
  have hs' : 0 < Z s - Function.leftLim Z s := hs
  let R := cadlagChordRelation Z
  let ℓ : unitInterval → unitInterval := fun _ => 0
  let T := triangulatedChordRelation Z ℓ
  have hdiag := cadlagChordRelation_refl Z
  let v := jumpLabelPoint Z s 1
  let l : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let r := jumpLabelPoint Z s l
  have hr : r ∈ faceBoundary Z s := jumpLabelPoint_mem_faceBoundary Z hZ1 hpos hj s l
  have hsv : IsFirstReturn Z s v := isFirstReturn_jumpLabelPoint_one Z hZ1 hpos hs'
  have ⟨hs₀, hv₁⟩ := StableLaminationDimension.face_jump_interior Z hZ0 hZ1 hpos hj hbefore hs'
  have hhit := jumpLabelPoint_hit Z hZ1 hpos hj s l
  have hsr : s < r := lt_of_le_of_ne hr.1 fun he => by
    change Z r = _ at hhit
    rw [← he] at hhit
    change Z s = Z s - (Z s - Function.leftLim Z s) * (1 / 2) at hhit
    linarith
  have hrv : r < v := lt_of_le_of_ne hr.2.1 fun he => by
    have hv_eq := ((isFirstReturn_iff Z hj).mp hsv).2.1
    change Z r = _ at hhit
    rw [he, hv_eq] at hhit
    change Function.leftLim Z s = Z s - (Z s - Function.leftLim Z s) * (1 / 2) at hhit
    linarith
  have hne_sr : boundaryPoint s ≠ boundaryPoint r := fun he =>
    hsr.ne (StableLaminationDimension.boundaryPoint_interior_inj ⟨hs₀, hsv.1.trans hv₁⟩ he)
  obtain ⟨z₀, hz₀⟩ := StableLaminationDimension.exists_mem_openChord s r
  have hcompat (q) (hq : q ∈ R) : NonCrossingPair (s, r) q := by
    have hp := mem_faceFanRelation_of_mem_faceBoundary Z ℓ hs' hr
    have hp' : (s, r) ∈ T := Or.inr (by simpa only [ℓ, jumpLabelPoint_zero] using hp)
    exact nonCrossingFamily_triangulatedChordRelation Z hZ1 hpos hj ℓ _ hp' q (Or.inl hq)
  have hz₀R : z₀ ∈ (codedSet R)ᶜ := by
    intro h
    obtain ⟨q, hq, he⟩ :=
      StableLaminationDimension.compatibleChord_eq_of_mem hdiag (p := (s, r)) hne_sr hcompat hz₀ h
    have hret := StableLaminationDimension.firstReturn_of_compatibleChord_eq Z hZ0 hZ1 hpos hj
      hbefore hsr hne_sr hq he
    exact hrv.ne (Subtype.ext (hret.2.trans hsv.2.symm))
  have hz₀K : z₀ ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) := hcoe.symm ▸ hz₀R
  have hcirc : stableFaceCircle Z z₀ = boundaryPoint '' faceBoundary Z s :=
    StableLaminationDimension.faceCircle_eq_of_fan Z hZ0 hZ1 hpos hj hafter hbefore hcoe
      hz₀K hs' hr hz₀
  let t : unitInterval := sInf {u : unitInterval | s < u ∧ Z u = Function.leftLim Z s}
  have hvt : v = t := jumpLabelPoint_one_eq_sInf Z hZ1 hpos hj hs'
  have hL : toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) :=
    Lemma3_9.toPlane_cadlagCompacts_eq_chordUnion Z hcoe
  have hz₀_plane :
      (z₀ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z) := by
    rw [← hL, Lemma3_9.planeComplement_eq_image]
    exact ⟨z₀, hz₀K, rfl⟩
  let U :=
    connectedComponentIn
      (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) (z₀ : ℂ)
  refine ⟨z₀, hz₀K, hcirc, ⟨(z₀ : ℂ), hz₀_plane, rfl⟩, ?_, ?_⟩
  · have hne_sv : boundaryPoint s ≠ boundaryPoint v := fun he =>
      hsv.1.ne (StableLaminationDimension.boundaryPoint_interior_inj ⟨hs₀, hsv.1.trans hv₁⟩ he)
    have hz₀_pos : 0 < lineSide (circlePoint s) (circlePoint v) (z₀ : ℂ) := by
      have hz₀' : (z₀ : ℂ) ∈ openSegment ℝ (circlePoint s) (circlePoint r) := hz₀
      rw [openSegment_eq_image_lineMap] at hz₀'
      obtain ⟨u, hu, hzu⟩ := hz₀'
      rw [← hzu, lineSide_lineMap, lineSide_self_left, mul_zero, zero_add]
      have hspan : (v : ℝ) - s < 1 := by
        have hs0' : (0 : ℝ) < s := hs₀
        have hv1' : (v : ℝ) < 1 := hv₁
        linarith [hs0', hv1']
      exact mul_pos hu.1 (lineSide_circlePoint_pos hsr hrv hspan)
    have h1_neg : lineSide (circlePoint s) (circlePoint v) 1 < 0 := by
      have hc0 : circlePoint 0 = (1 : ℂ) := Lemma3_9.boundaryPoint_zero_coe
      rw [← hc0]
      have hv0 : (v : ℝ) - ((0 : unitInterval) : ℝ) < 1 := by
        have hv1' : (v : ℝ) < 1 := hv₁
        have h0_nn : (0 : ℝ) ≤ ((0 : unitInterval) : ℝ) := (0 : unitInterval).2.1
        linarith [hv1', h0_nn]
      exact lineSide_circlePoint_neg_left hs₀ hsv.1 hv0
    have hsvR : (s, v) ∈ cadlagChordRelation Z := Or.inr (Or.inl hsv)
    have hne0 : ∀ x ∈ U, lineSide (circlePoint s) (circlePoint v) x ≠ 0 := by
      intro x hx h0
      have hx_compl := connectedComponentIn_subset _ _ hx
      let w : ClosedDisk := ⟨x, hx_compl.1⟩
      have hw_seg : x ∈ segment ℝ (circlePoint s) (circlePoint v) :=
        mem_segment_of_lineSide_eq_zero hne_sv (z := w) h0
      exact hx_compl.2 (Set.mem_biUnion hsvR hw_seg)
    intro y hy
    change y ∈ halfPlaneAwayFromOne (circlePoint s) (circlePoint t)
    rw [← hvt, mem_halfPlaneAwayFromOne_iff]
    have hy_pos : 0 < lineSide (circlePoint s) (circlePoint v) y :=
      isPreconnected_connectedComponentIn.lt_of_ne (continuous_lineSide _ _).continuousOn
        hne0 ⟨(z₀ : ℂ), mem_connectedComponentIn hz₀_plane, hz₀_pos⟩ hy
    exact mul_neg_of_pos_of_neg hy_pos h1_neg
  · change segment ℝ (circlePoint s) (circlePoint t) ⊆ closure U
    rw [← hvt]
    intro x hx
    have hxD : x ∈ Metric.closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint s).2 (boundaryPoint v).2 hx
    let w : ClosedDisk := ⟨x, hxD⟩
    have hs_cl : boundaryPoint s ∈ closure (connectedComponentIn (codedSet R)ᶜ z₀) := by
      rw [← hcoe]
      have hmem : boundaryPoint s ∈ stableFaceCircle Z z₀ := by
        rw [hcirc]
        exact ⟨s, left_mem_faceBoundary Z s, rfl⟩
      exact hmem.1
    have hv_cl : boundaryPoint v ∈ closure (connectedComponentIn (codedSet R)ᶜ z₀) := by
      rw [← hcoe]
      have hmem : boundaryPoint v ∈ stableFaceCircle Z z₀ := by
        rw [hcirc]
        exact ⟨v, jumpLabelPoint_mem_faceBoundary Z hZ1 hpos hj s 1, rfl⟩
      exact hmem.1
    have hw_cl : w ∈ closure (connectedComponentIn ((cadlagCompacts Z : Set ClosedDisk)ᶜ) z₀) := by
      rw [hcoe]
      exact StableLaminationDimension.closure_component_segment (w := w) hdiag hz₀R hs_cl hv_cl hx
    have hcl_eq :=
      Lemma3_9.image_closure_connectedComponentIn_compl (cadlagCompacts Z) z₀ hz₀K
    rw [hL] at hcl_eq
    change _ = closure U at hcl_eq
    rw [← hcl_eq]
    exact ⟨w, hw_cl, rfl⟩

private theorem planeComponent_eq_of_stableFaceCircle_eq (Z : D 1 ℝ)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hcoe : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z))
    {z₁ z₂ : ClosedDisk}
    (hz₁ : z₁ ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ))
    (hz₂ : z₂ ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ))
    (hcirc : stableFaceCircle Z z₁ = stableFaceCircle Z z₂) :
    connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) (z₁ : ℂ) =
      connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) (z₂ : ℂ) := by
  let R := cadlagChordRelation Z
  have hdiag := cadlagChordRelation_refl Z
  have hclosed : IsClosed (codedSet R) := hcoe ▸ (cadlagCompacts Z).isCompact.isClosed
  have hNC : NonCrossingFamily R := nonCrossingFamily_cadlagChordRelation Z hj
  have hz₁R : z₁ ∈ (codedSet R)ᶜ := hcoe ▸ hz₁
  have hz₂R : z₂ ∈ (codedSet R)ᶜ := hcoe ▸ hz₂
  let K₁ : Set ℂ := Subtype.val '' closure (connectedComponentIn (codedSet R)ᶜ z₁)
  let K₂ : Set ℂ := Subtype.val '' closure (connectedComponentIn (codedSet R)ᶜ z₂)
  have hK₁ : closure (convexHull ℝ (K₁ ∩ Metric.sphere (0 : ℂ) 1)) = K₁ :=
    StableLaminationDimension.geomComponent_closure_eq_convexHull hdiag hclosed hNC hz₁R
  have hK₂ : closure (convexHull ℝ (K₂ ∩ Metric.sphere (0 : ℂ) 1)) = K₂ :=
    StableLaminationDimension.geomComponent_closure_eq_convexHull hdiag hclosed hNC hz₂R
  have hinter₁ : K₁ ∩ Metric.sphere (0 : ℂ) 1 = Subtype.val '' stableFaceCircle Z z₁ := by
    dsimp only [K₁]
    rw [← hcoe, ← Lemma3_9.image_range_boundaryPoint,
      ← Set.image_inter Subtype.val_injective]
    rfl
  have hinter₂ : K₂ ∩ Metric.sphere (0 : ℂ) 1 = Subtype.val '' stableFaceCircle Z z₂ := by
    dsimp only [K₂]
    rw [← hcoe, ← Lemma3_9.image_range_boundaryPoint,
      ← Set.image_inter Subtype.val_injective]
    rfl
  have hKeq : K₁ = K₂ := by
    rw [← hK₁, ← hK₂, hinter₁, hinter₂, hcirc]
  have hcleq :
      closure (connectedComponentIn (codedSet R)ᶜ z₁) =
        closure (connectedComponentIn (codedSet R)ᶜ z₂) := by
    rw [← Set.preimage_image_eq (closure (connectedComponentIn (codedSet R)ᶜ z₁))
        Subtype.val_injective,
      ← Set.preimage_image_eq (closure (connectedComponentIn (codedSet R)ᶜ z₂))
        Subtype.val_injective]
    exact congrArg (Set.preimage Subtype.val) hKeq
  have hz₂_cl : z₂ ∈ closure (connectedComponentIn (codedSet R)ᶜ z₁) := by
    rw [hcleq]
    exact subset_closure (mem_connectedComponentIn hz₂R)
  have hz₂_mem : z₂ ∈ connectedComponentIn (codedSet R)ᶜ z₁ :=
    StableLaminationDimension.mem_component_of_mem_closure hclosed hz₂_cl hz₂R
  have hcomp_R :
      connectedComponentIn (codedSet R)ᶜ z₁ = connectedComponentIn (codedSet R)ᶜ z₂ :=
    connectedComponentIn_eq hz₂_mem
  have hcomp_K :
      connectedComponentIn ((cadlagCompacts Z : Set ClosedDisk)ᶜ) z₁ =
        connectedComponentIn ((cadlagCompacts Z : Set ClosedDisk)ᶜ) z₂ := by
    rw [hcoe]
    exact hcomp_R
  have hL : toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) :=
    Lemma3_9.toPlane_cadlagCompacts_eq_chordUnion Z hcoe
  rw [← hL, ← Lemma3_9.image_connectedComponentIn_compl (cadlagCompacts Z) z₁ hz₁,
    ← Lemma3_9.image_connectedComponentIn_compl (cadlagCompacts Z) z₂ hz₂, hcomp_K]

private theorem jump_eq_of_isFaceOf (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z)
    (hcoe : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z))
    {z : ClosedDisk} (hz : z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ))
    {u s : unitInterval}
    (hcirc : stableFaceCircle Z z = boundaryPoint '' faceBoundary Z u)
    (hs : 0 < pathJump Z s)
    (hface : IsFaceOfAux Z s
      (connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) (z : ℂ))) :
    s = u := by
  have hs' : 0 < Z s - Function.leftLim Z s := hs
  have hL : toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) :=
    Lemma3_9.toPlane_cadlagCompacts_eq_chordUnion Z hcoe
  have hs_cl : circlePoint s ∈
      closure (connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) (z : ℂ)) :=
    hface.2.2 (left_mem_segment ℝ _ _)
  have hs_sph : circlePoint s ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact Lemma3_9.norm_circlePoint s
  have hs_inter : circlePoint s ∈
      closure (connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ toPlane (cadlagCompacts Z)) (z : ℂ)) ∩
        Metric.sphere (0 : ℂ) 1 := by
    rw [hL]
    exact ⟨hs_cl, hs_sph⟩
  rw [← Lemma3_9.image_stableFaceCircle Z z hz, hcirc] at hs_inter
  obtain ⟨_, ⟨r, hr, rfl⟩, hrs⟩ := hs_inter
  have ⟨hs₀, hv₁⟩ := StableLaminationDimension.face_jump_interior Z hZ0 hZ1 hpos hj hbefore hs'
  have hsv := (isFirstReturn_jumpLabelPoint_one Z hZ1 hpos hs').1
  have hbrs : boundaryPoint s = boundaryPoint r := Subtype.ext hrs.symm
  have hsr_eq : s = r :=
    StableLaminationDimension.boundaryPoint_interior_inj ⟨hs₀, hsv.trans hv₁⟩ hbrs
  have hs_fb : s ∈ faceBoundary Z u := hsr_eq.symm ▸ hr
  by_contra hne
  have hus : u < s := lt_of_le_of_ne hs_fb.1 (Ne.symm hne)
  have hle : Z s ≤ Function.leftLim Z s := faceBoundary_le_leftLim_aux hs_fb hus le_rfl
  exact (sub_pos.mp hs').not_ge hle

/-- **Proposition 3.10.** For `1 < θ < 2`, almost surely: for every jump time `s` of `X^exc`, with
`t = inf {u > s : X^exc_u = X^exc_{s-}}`, there is a unique face `U` of `L(X^exc)` contained in
`H^s_t` whose closure contains `[e^{-2iπs}, e^{-2iπt}]`; and `s ↦ U` is a bijection from the jump
times of `X^exc` onto the faces of `L(X^exc)`. -/
theorem main {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      let L := chordUnion (cadlagChordRelation Z)
      let IsFaceOf : unitInterval → Set ℂ → Prop := fun s U =>
        let t : unitInterval := sInf {u : unitInterval | s < u ∧ Z u = Function.leftLim Z s}
        U ∈ faces L ∧ U ⊆ halfPlaneAwayFromOne (circlePoint s) (circlePoint t) ∧
          segment ℝ (circlePoint s) (circlePoint t) ⊆ closure U
      (∀ s : unitInterval, 0 < pathJump Z s → ∃! U, IsFaceOf s U) ∧
        ∀ U ∈ faces L, ∃! s : unitInterval, 0 < pathJump Z s ∧ IsFaceOf s U := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  filter_upwards [levyExcLaw_endpoints_pos hθ', ae_leftLim_le_levyExcLaw hθ',
    ae_stableLaminationRegularity_levyExcLaw hθ,
    ae_stableFaceBoundary_characterization hθ] with Z ⟨hZ0, hpos, hZ1, _⟩ hj
      ⟨_, hmin, hafter, hbefore, hlocal⟩ ⟨hchar, _⟩
  have hcoe : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z) :=
    coe_cadlagCompacts Z hZ0 hZ1 hpos hj hmin hafter hbefore hlocal
  have hL : toPlane (cadlagCompacts Z) = chordUnion (cadlagChordRelation Z) :=
    Lemma3_9.toPlane_cadlagCompacts_eq_chordUnion Z hcoe
  change (∀ s : unitInterval, 0 < pathJump Z s → ∃! U, IsFaceOfAux Z s U) ∧
    ∀ U ∈ faces (chordUnion (cadlagChordRelation Z)),
      ∃! s : unitInterval, 0 < pathJump Z s ∧ IsFaceOfAux Z s U
  constructor
  · intro s hs
    obtain ⟨z₀, hz₀, hcirc₀, hface₀⟩ :=
      exists_canonical_face Z hZ0 hZ1 hpos hj hafter hbefore hcoe hs
    refine ⟨connectedComponentIn
        (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) (z₀ : ℂ),
      hface₀, ?_⟩
    intro U hU
    rcases hU.1 with ⟨x, hx, rfl⟩
    have hx' : x ∈ Metric.closedBall (0 : ℂ) 1 \ toPlane (cadlagCompacts Z) := by
      rwa [hL]
    let z : ClosedDisk := ⟨x, hx'.1⟩
    have hz : z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) := fun h => hx'.2 ⟨z, h, rfl⟩
    obtain ⟨u, _, hcirc⟩ := hchar z hz
    have hsu : s = u :=
      jump_eq_of_isFaceOf Z hZ0 hZ1 hpos hj hbefore hcoe hz hcirc hs hU
    rw [← hsu] at hcirc
    exact planeComponent_eq_of_stableFaceCircle_eq Z hj hcoe hz hz₀ (hcirc.trans hcirc₀.symm)
  · intro U hU
    rcases hU with ⟨x, hx, rfl⟩
    have hx' : x ∈ Metric.closedBall (0 : ℂ) 1 \ toPlane (cadlagCompacts Z) := by
      rwa [hL]
    let z : ClosedDisk := ⟨x, hx'.1⟩
    have hz : z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ) := fun h => hx'.2 ⟨z, h, rfl⟩
    obtain ⟨u, hu, hcirc⟩ := hchar z hz
    have hu_jump : 0 < pathJump Z u := hu
    obtain ⟨z₀, hz₀, hcirc₀, hface₀⟩ :=
      exists_canonical_face Z hZ0 hZ1 hpos hj hafter hbefore hcoe hu_jump
    have hcomp_eq :
        connectedComponentIn
            (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) x =
          connectedComponentIn
            (Metric.closedBall (0 : ℂ) 1 \ chordUnion (cadlagChordRelation Z)) (z₀ : ℂ) :=
      planeComponent_eq_of_stableFaceCircle_eq Z hj hcoe hz hz₀ (hcirc.trans hcirc₀.symm)
    refine ⟨u, ⟨hu_jump, ?_⟩, ?_⟩
    · rw [hcomp_eq]
      exact hface₀
    · rintro s ⟨hs, hs_face⟩
      exact jump_eq_of_isFaceOf Z hZ0 hZ1 hpos hj hbefore hcoe hz hcirc hs hs_face

end StableLaminations.Proofs.Numbered.Proposition3_10
