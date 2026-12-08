module

public import StableLaminations.DefsAux
public import StableLaminations.Proofs.Numbered.Definition1_1Dissection
public import BGW.Combinatorics.Dissection.DualTreeAux5
public import Mathlib.Analysis.Convex.Join

/-!
# Proof of `StableLaminations.definition_1_1_faces`

The library describes the faces of a dissection through spans: in the cut coordinates `c ↦ c + 1`,
every edge is a span `(lo, hi)` with `lo < hi`, and the next-dart orbit of the backward dart of a
nonunit span `P` consists of `P` and of the maximal spans properly inside `P`.

Geometrically, the components of the complement of the dissection inside the polygon are the sign
cells of the edge lines. The cell of a nonunit span `P` is the set of interior points lying on the
side of `P` of every edge containing `P`, and on the opposite side of every other edge. Its boundary
edges are `P` and the maximal spans inside `P`, which gives the degree.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition1_1Faces

open StableLaminations
open StableLaminations.Proofs.Numbered.Definition1_1Dissection
open BGW.Combinatorics.Dissection.Internal

/-! ### Oriented areas -/

/-- Twice the oriented area of the triangle `(a, b, z)`. -/
private def cr (a b z : ℂ) : ℝ :=
  (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re)

/-- Real functions on the plane that are affine along segments. -/
private def IsAff (f : ℂ → ℝ) : Prop :=
  ∀ (x y : ℂ) (u v : ℝ), u + v = 1 → f (u • x + v • y) = u * f x + v * f y

private theorem isAff_cr (a b : ℂ) : IsAff (cr a b) := by
  intro x y u v huv
  simp only [cr, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination ((b.re - a.re) * a.im - (b.im - a.im) * a.re) * huv

private theorem IsAff.const_mul {f : ℂ → ℝ} (hf : IsAff f) (s : ℝ) :
    IsAff (fun w => s * f w) := by
  intro x y u v huv
  simp only [hf x y u v huv]
  ring

private theorem convex_nonneg {f : ℂ → ℝ} (hf : IsAff f) : Convex ℝ {w | 0 ≤ f w} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [hf x y u v huv]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

private theorem hull_nonneg {f : ℂ → ℝ} (hf : IsAff f) {T : Set ℂ} (hT : ∀ x ∈ T, 0 ≤ f x)
    {z : ℂ} (hz : z ∈ convexHull ℝ T) : 0 ≤ f z :=
  convexHull_min hT (convex_nonneg hf) hz

private theorem hull_nonpos {f : ℂ → ℝ} (hf : IsAff f) {T : Set ℂ} (hT : ∀ x ∈ T, f x ≤ 0)
    {z : ℂ} (hz : z ∈ convexHull ℝ T) : f z ≤ 0 := by
  have h : 0 ≤ (fun w => -1 * f w) z :=
    hull_nonneg (hf.const_mul (-1)) (fun x hx => by
      have := hT x hx
      show 0 ≤ -1 * f x
      linarith) hz
  have h' : 0 ≤ -1 * f z := h
  linarith

private theorem convex_pos {f : ℂ → ℝ} (hf : IsAff f) : Convex ℝ {w | 0 < f w} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [hf x y u v huv]
  rcases hu.eq_or_lt with rfl | hu'
  · rw [zero_add] at huv
    rw [huv, zero_mul, zero_add, one_mul]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv hy.le)

private theorem hull_neg {f : ℂ → ℝ} (hf : IsAff f) {T : Set ℂ} (hT : ∀ x ∈ T, f x < 0)
    {z : ℂ} (hz : z ∈ convexHull ℝ T) : f z < 0 := by
  have h : 0 < (fun w => -1 * f w) z :=
    convexHull_min (fun x hx => by
      have := hT x hx
      show 0 < -1 * f x
      linarith) (convex_pos (hf.const_mul (-1))) hz
  have h' : 0 < -1 * f z := h
  linarith

private theorem cr_left (a b : ℂ) : cr a b a = 0 := by simp [cr]

private theorem cr_right (a b : ℂ) : cr a b b = 0 := by simp only [cr]; ring

private theorem cr_cycle (a b c : ℂ) : cr b c a = cr a b c := by simp only [cr]; ring

private theorem continuous_cr (a b : ℂ) : Continuous (cr a b) :=
  (continuous_const.mul (Complex.continuous_im.sub continuous_const)).sub
    (continuous_const.mul (Complex.continuous_re.sub continuous_const))

private theorem cr_eq_zero_of_mem_segment {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    cr a b z = 0 := by
  obtain ⟨u, v, _, _, huv, rfl⟩ := hz
  rw [isAff_cr a b a b u v huv, cr_left, cr_right]
  ring

/-- A point of the closed unit disk on the line through two distinct points of the unit circle lies
on the chord joining them. -/
private theorem mem_segment_of_cr_eq_zero {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) (hz : ‖z‖ ≤ 1) (h : cr a b z = 0) : z ∈ segment ℝ a b := by
  have hline : ∃ t : ℝ, AffineMap.lineMap a b t = z := by
    by_cases hR : b.re = a.re
    · have hI : b.im - a.im ≠ 0 := sub_ne_zero.mpr fun h' => hab (Complex.ext hR h').symm
      have hZ : z.re = a.re := by
        simp only [cr] at h
        rw [hR, sub_self, zero_mul, zero_sub, neg_eq_zero] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hI)
      refine ⟨(z.im - a.im) / (b.im - a.im), ?_⟩
      apply Complex.ext <;> simp only [AffineMap.lineMap_apply_module, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      · rw [hR, hZ]
        ring
      · field_simp
        ring
    · refine ⟨(z.re - a.re) / (b.re - a.re), ?_⟩
      have hR' := sub_ne_zero.mpr hR
      simp only [cr] at h
      apply Complex.ext <;> simp only [AffineMap.lineMap_apply_module, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      · field_simp
        ring
      · field_simp
        linear_combination -h
  obtain ⟨t, ht⟩ := hline
  have hn : 0 < Complex.normSq (b - a) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm)
  have hsq : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hrel : Complex.normSq (AffineMap.lineMap a b t) =
      1 - t * (1 - t) * Complex.normSq (b - a) := by
    have ha' : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha, one_pow]
    have hb' : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb, one_pow]
    have hcalc : Complex.normSq (AffineMap.lineMap a b t) =
        (1 - t) * Complex.normSq a + t * Complex.normSq b -
          t * (1 - t) * Complex.normSq (b - a) := by
      simp only [Complex.normSq_apply, AffineMap.lineMap_apply_module, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.sub_re,
        Complex.sub_im]
      ring
    rw [hcalc, ha', hb']
    ring
  rw [ht] at hrel
  have hnn : 0 ≤ t * (1 - t) := nonneg_of_mul_nonneg_left (by linarith) hn
  rw [segment_eq_image_lineMap]
  refine ⟨t, ⟨?_, ?_⟩, ht⟩
  · exact le_of_not_gt fun h' => (mul_neg_of_neg_of_pos h' (by linarith)).not_ge hnn
  · exact le_of_not_gt fun h' => (mul_neg_of_pos_of_neg (by linarith) (by linarith)).not_ge hnn

/-- A point strictly on the positive side of the three sides of a triangle lies in the triangle. -/
private theorem mem_convexHull_of_cr_pos {A B C w : ℂ} (h1 : 0 < cr A B w) (h2 : 0 < cr B C w)
    (h3 : 0 < cr C A w) : w ∈ convexHull ℝ ({A, B, C} : Set ℂ) := by
  obtain ⟨s, hs⟩ : ∃ s, s = cr A B w + cr B C w + cr C A w := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; linarith
  have key : s • w = cr B C w • A + cr C A w • B + cr A B w • C := by
    rw [hs]
    apply Complex.ext <;>
      simp only [cr, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] <;>
      ring
  have hw : w = (cr B C w / s) • A + (cr C A w / s) • B + (cr A B w / s) • C := by
    calc w = s⁻¹ • (s • w) := by rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
      _ = s⁻¹ • (cr B C w • A + cr C A w • B + cr A B w • C) := by rw [key]
      _ = (cr B C w / s) • A + (cr C A w / s) • B + (cr A B w / s) • C := by
        simp only [smul_add, smul_smul, div_eq_inv_mul]
  rw [hw]
  have hcv := convex_convexHull ℝ ({A, B, C} : Set ℂ)
  have hA : A ∈ convexHull ℝ ({A, B, C} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hB : B ∈ convexHull ℝ ({A, B, C} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hC : C ∈ convexHull ℝ ({A, B, C} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have := hcv.sum_mem (t := (Finset.univ : Finset (Fin 3)))
    (w := ![cr B C w / s, cr C A w / s, cr A B w / s]) (z := ![A, B, C]) ?_ ?_ ?_
  · simpa [Fin.sum_univ_three, add_assoc] using this
  · intro i _
    fin_cases i
    · simpa using (div_pos h2 hs0).le
    · simpa using (div_pos h3 hs0).le
    · simpa using (div_pos h1 hs0).le
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hs0.ne', hs]
    ring
  · intro i _
    fin_cases i
    · simpa using hA
    · simpa using hB
    · simpa using hC

/-! ### Polygon vertices in cut coordinates -/

/-- The polygon vertex at cut coordinate `c`, that is the library vertex `c + 1`. -/
private noncomputable def vtx {n : ℕ} (c : Fin (n + 1)) : ℂ :=
  (boundaryPoint (polygonVertexTime (cutVertex c)) : ℂ)

/-- The clockwise angle of the vertex at cut coordinate `c`. -/
private noncomputable def ang {n : ℕ} (c : Fin (n + 1)) : ℝ :=
  2 * Real.pi * ((c.val : ℝ) + 1) / ((n : ℝ) + 1)

private theorem vtx_re_im {n : ℕ} (c : Fin (n + 1)) :
    (vtx c).re = Real.cos (ang c) ∧ (vtx c).im = -Real.sin (ang c) := by
  have key (x : ℝ) : (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))).re =
      Real.cos (2 * Real.pi * x) ∧
      (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))).im = -Real.sin (2 * Real.pi * x) := by
    have h : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    exact ⟨rfl, rfl⟩
  have hv : vtx c = Complex.exp (-2 * Real.pi * Complex.I *
      ((((cutVertex c).val : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) := rfl
  obtain ⟨k1, k2⟩ := key (((cutVertex c).val : ℝ) / ((n : ℝ) + 1))
  rw [hv, k1, k2]
  by_cases hc : c = Fin.last n
  · have h0 : (cutVertex c).val = 0 := by simp [cutVertex, hc]
    have ha : ang c = 2 * Real.pi := by
      rw [ang, hc, Fin.val_last, mul_div_assoc, div_self (by positivity), mul_one]
    rw [h0, ha]
    simp
  · have h1 : (cutVertex c).val = c.val + 1 := by
      simp [cutVertex, Fin.val_add_one, hc]
    have ha : 2 * Real.pi * (((cutVertex c).val : ℝ) / ((n : ℝ) + 1)) = ang c := by
      rw [h1, ang]
      push_cast
      ring
    rw [ha]
    exact ⟨rfl, rfl⟩

private theorem norm_vtx {n : ℕ} (c : Fin (n + 1)) : ‖vtx c‖ = 1 :=
  BrownianAux.norm_boundaryPoint _

private theorem key_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v < Real.pi) :
    0 < Real.sin (2 * u) + Real.sin (2 * v) - Real.sin (2 * u + 2 * v) := by
  have h : Real.sin (2 * u) + Real.sin (2 * v) - Real.sin (2 * u + 2 * v) =
      4 * Real.sin u * Real.sin v * Real.sin (u + v) := by
    rw [show 2 * u + 2 * v = 2 * (u + v) by ring, Real.sin_two_mul, Real.sin_two_mul,
      Real.sin_two_mul, Real.sin_add, Real.cos_add]
    linear_combination (-2 * Real.sin u * Real.cos u) * Real.sin_sq_add_cos_sq v +
      (-2 * Real.sin v * Real.cos v) * Real.sin_sq_add_cos_sq u
  rw [h]
  have h1 := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi hv (by linarith)
  have h3 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < u + v) huv
  exact mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3

private theorem cr_vtx {n : ℕ} (a b c : Fin (n + 1)) :
    cr (vtx a) (vtx b) (vtx c) =
      Real.sin (ang b - ang c) + Real.sin (ang a - ang b) + Real.sin (ang c - ang a) := by
  simp only [cr, (vtx_re_im a).1, (vtx_re_im a).2, (vtx_re_im b).1, (vtx_re_im b).2,
    (vtx_re_im c).1, (vtx_re_im c).2, Real.sin_sub]
  ring

private theorem ang_sub {n : ℕ} (a b : Fin (n + 1)) :
    ang b - ang a = 2 * Real.pi * (((b.val : ℝ) - a.val) / ((n : ℝ) + 1)) := by
  simp only [ang]
  ring

private theorem ang_sub_pos {n : ℕ} {a b : Fin (n + 1)} (h : a < b) : 0 < ang b - ang a := by
  rw [ang_sub]
  have : (a.val : ℝ) < b.val := by exact_mod_cast Fin.lt_def.mp h
  have hp := Real.pi_pos
  exact mul_pos (by positivity) (div_pos (by linarith) (by positivity))

private theorem ang_sub_lt {n : ℕ} (a b : Fin (n + 1)) : ang b - ang a < 2 * Real.pi := by
  rw [ang_sub]
  have hb : (b.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp b.isLt
  have ha : (0 : ℝ) ≤ a.val := by positivity
  have hp := Real.pi_pos
  have h : ((b.val : ℝ) - a.val) / ((n : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  nlinarith

private theorem key_pos' {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hXY : X + Y < 2 * Real.pi) :
    0 < Real.sin X + Real.sin Y - Real.sin (X + Y) := by
  have h := key_pos (u := X / 2) (v := Y / 2) (by linarith) (by linarith) (by linarith)
  rwa [show 2 * (X / 2) = X by ring, show 2 * (Y / 2) = Y by ring] at h

private theorem cr_vtx_pos {n : ℕ} {a b c : Fin (n + 1)} (hac : a < c) (hcb : c < b) :
    0 < cr (vtx a) (vtx b) (vtx c) := by
  have h := key_pos' (ang_sub_pos hac) (ang_sub_pos hcb)
    (by linarith [ang_sub_lt a b])
  rw [cr_vtx, show ang a - ang b = -((ang c - ang a) + (ang b - ang c)) by ring, Real.sin_neg]
  linarith

private theorem cr_vtx_neg_left {n : ℕ} {a b c : Fin (n + 1)} (hca : c < a) (hab : a < b) :
    cr (vtx a) (vtx b) (vtx c) < 0 := by
  have h := key_pos' (ang_sub_pos hca) (ang_sub_pos hab)
    (by linarith [ang_sub_lt c b])
  rw [cr_vtx, show ang b - ang c = (ang a - ang c) + (ang b - ang a) by ring,
    show ang a - ang b = -(ang b - ang a) by ring,
    show ang c - ang a = -(ang a - ang c) by ring, Real.sin_neg, Real.sin_neg]
  linarith

private theorem cr_vtx_neg_right {n : ℕ} {a b c : Fin (n + 1)} (hab : a < b) (hbc : b < c) :
    cr (vtx a) (vtx b) (vtx c) < 0 := by
  have h := key_pos' (ang_sub_pos hab) (ang_sub_pos hbc)
    (by linarith [ang_sub_lt a c])
  rw [cr_vtx, show ang b - ang c = -(ang c - ang b) by ring,
    show ang a - ang b = -(ang b - ang a) by ring,
    show ang c - ang a = (ang b - ang a) + (ang c - ang b) by ring, Real.sin_neg, Real.sin_neg]
  linarith

private theorem cr_vtx_nonneg {n : ℕ} {a b c : Fin (n + 1)} (hac : a ≤ c) (hcb : c ≤ b) :
    0 ≤ cr (vtx a) (vtx b) (vtx c) := by
  rcases hac.eq_or_lt with rfl | hac
  · rw [cr_left]
  rcases hcb.eq_or_lt with rfl | hcb
  · rw [cr_right]
  exact (cr_vtx_pos hac hcb).le

private theorem cr_vtx_nonpos {n : ℕ} {a b c : Fin (n + 1)} (hab : a < b)
    (hc : c ≤ a ∨ b ≤ c) : cr (vtx a) (vtx b) (vtx c) ≤ 0 := by
  rcases hc with hc | hc
  · rcases hc.eq_or_lt with rfl | hc
    · rw [cr_left]
    · exact (cr_vtx_neg_left hc hab).le
  · rcases hc.eq_or_lt with rfl | hc
    · rw [cr_right]
    · exact (cr_vtx_neg_right hab hc).le

private theorem eq_of_cr_vtx_eq_zero {n : ℕ} {a b c : Fin (n + 1)} (hab : a < b)
    (h : cr (vtx a) (vtx b) (vtx c) = 0) : c = a ∨ c = b := by
  rcases lt_trichotomy c a with hca | rfl | hac
  · exact ((cr_vtx_neg_left hca hab).ne h).elim
  · exact Or.inl rfl
  rcases lt_trichotomy c b with hcb | rfl | hbc
  · exact ((cr_vtx_pos hac hcb).ne' h).elim
  · exact Or.inr rfl
  · exact ((cr_vtx_neg_right hab hbc).ne h).elim

private theorem vtx_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (vtx (n := n)) := by
  have key : ∀ {a b : Fin (n + 1)}, a < b → vtx a = vtx b → False := by
    intro a b hab h
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin (n + 1), c ≠ a ∧ c ≠ b := by
      by_contra hc
      push Not at hc
      have h0 := hc ⟨0, by omega⟩
      have h1 := hc ⟨1, by omega⟩
      have h2 := hc ⟨2, by omega⟩
      have hv := Fin.lt_def.mp hab
      simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
      omega
    have hz : cr (vtx a) (vtx b) (vtx c) ≠ 0 := fun h0 =>
      (eq_of_cr_vtx_eq_zero hab h0).elim hca hcb
    apply hz
    rw [h]
    simp [cr]
  intro a b h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact key hab h
  · exact key hba h.symm

/-- The polygon hull. -/
private noncomputable def hullP (n : ℕ) : Set ℂ := convexHull ℝ (range (vtx (n := n)))

/-- The open polygon. -/
private noncomputable def pin (n : ℕ) : Set ℂ := interior (hullP n)

private theorem hullP_subset_ball (n : ℕ) : hullP n ⊆ Metric.closedBall (0 : ℂ) 1 :=
  convexHull_min (by rintro _ ⟨c, rfl⟩; simp [norm_vtx])
    (convex_closedBall 0 1)

/-- The paper's polygon vertices are the vertices in cut coordinates. -/
private theorem paper_vtx (n : ℕ) :
    polygonVertex (n + 1) '' Iio (n + 1) = range (vtx (n := n)) := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨-clockVertex (n := n) k - 1, ?_⟩
    rw [polygonVertex_clockVertex_eq (mem_Iio.mp hk)]
    simp only [vtx, cutVertex, sub_add_cancel]
  · rintro ⟨c, rfl⟩
    exact ⟨(-(cutVertex c)).val, mem_Iio.mpr (-(cutVertex c)).isLt, polygonVertex_neg_eq _⟩

/-- A point of the polygon on the positive side of the chord `(a, b)` lies in the convex hull of
the vertices between `a` and `b`. -/
private theorem cut {n : ℕ} (hn : 2 ≤ n) {a b : Fin (n + 1)} (hab : a < b) {z : ℂ}
    (hz : z ∈ hullP n) (hpos : 0 < cr (vtx a) (vtx b) z) :
    z ∈ convexHull ℝ (vtx '' Icc a b) := by
  set I : Set ℂ := vtx '' Icc a b
  set O : Set ℂ := vtx '' {c | c < a ∨ b < c}
  have hsplit : range (vtx (n := n)) = I ∪ O := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      by_cases h1 : c < a
      · exact Or.inr ⟨c, Or.inl h1, rfl⟩
      by_cases h2 : b < c
      · exact Or.inr ⟨c, Or.inr h2, rfl⟩
      exact Or.inl ⟨c, ⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩
    · rintro (⟨c, _, rfl⟩ | ⟨c, _, rfl⟩) <;> exact ⟨c, rfl⟩
  have hz' : z ∈ convexHull ℝ (I ∪ O) := by
    rw [← hsplit]
    exact hz
  rcases O.eq_empty_or_nonempty with hOe | hOne
  · rwa [hOe, union_empty] at hz'
  have hIne : I.Nonempty := ⟨vtx a, a, ⟨le_rfl, hab.le⟩, rfl⟩
  rw [convexHull_union hIne hOne, mem_convexJoin] at hz'
  obtain ⟨x, hx, y, hy, hzxy⟩ := hz'
  have hf := isAff_cr (vtx a) (vtx b)
  have hfx : 0 ≤ cr (vtx a) (vtx b) x := by
    apply hull_nonneg hf _ hx
    rintro _ ⟨c, hc, rfl⟩
    exact cr_vtx_nonneg hc.1 hc.2
  have hfy : cr (vtx a) (vtx b) y < 0 := by
    apply hull_neg hf _ hy
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · exact cr_vtx_neg_left hc hab
    · exact cr_vtx_neg_right hab hc
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hzxy
  rw [hf x y u v huv] at hpos
  have hd : 0 < cr (vtx a) (vtx b) x - cr (vtx a) (vtx b) y := by linarith
  have hd' : cr (vtx a) (vtx b) x - cr (vtx a) (vtx b) y ≠ 0 := hd.ne'
  obtain ⟨s, hs⟩ : ∃ s, s = cr (vtx a) (vtx b) x /
      (cr (vtx a) (vtx b) x - cr (vtx a) (vtx b) y) := ⟨_, rfl⟩
  have hvs : v < s := by
    rw [hs, lt_div_iff₀ hd]
    have hu' : u = 1 - v := by linarith
    rw [hu'] at hpos
    nlinarith
  have hs0 : 0 < s := lt_of_le_of_lt hv hvs
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hd]
    linarith
  have hfm : cr (vtx a) (vtx b) ((1 - s) • x + s • y) = 0 := by
    rw [hf x y (1 - s) s (by ring), hs]
    field_simp
    ring
  have hsub : convexHull ℝ I ⊆ hullP n :=
    convexHull_mono (by rw [hsplit]; exact subset_union_left)
  have hsubO : convexHull ℝ O ⊆ hullP n :=
    convexHull_mono (by rw [hsplit]; exact subset_union_right)
  have hmB : (1 - s) • x + s • y ∈ Metric.closedBall (0 : ℂ) 1 :=
    convex_closedBall (0 : ℂ) 1 (hullP_subset_ball n (hsub hx))
      (hullP_subset_ball n (hsubO hy)) (by linarith) hs0.le (by ring)
  have hmseg := mem_segment_of_cr_eq_zero (norm_vtx a) (norm_vtx b)
    (fun e => hab.ne (vtx_injective hn e)) (mem_closedBall_zero_iff.mp hmB) hfm
  have hmI : (1 - s) • x + s • y ∈ convexHull ℝ I :=
    segment_subset_convexHull (s := I) (mem_image_of_mem _ ⟨le_rfl, hab.le⟩)
      (mem_image_of_mem _ ⟨hab.le, le_rfl⟩) hmseg
  have heq : u • x + v • y = (1 - v / s) • x + (v / s) • ((1 - s) • x + s • y) := by
    have hu' : u = 1 - v := by linarith
    have hs0' : s ≠ 0 := hs0.ne'
    rw [hu']
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul] <;> field_simp <;> ring
  rw [heq]
  exact (convex_convexHull ℝ I) hx hmI (by rw [sub_nonneg, div_le_one hs0]; exact hvs.le)
    (div_nonneg hv hs0.le) (by ring)

/-! ### Spans -/

variable {n : ℕ} {D : PolygonDissection n}

private theorem lo_lt_hi' (P : Span D) : lo P < hi P := P.2.1

private theorem span_ext' {P Q : Span D} (h1 : lo P = lo Q) (h2 : hi P = hi Q) : P = Q :=
  Subtype.ext (Prod.ext h1 h2)

private theorem inside_self (P : Span D) : inside P P := ⟨le_rfl, le_rfl⟩

private theorem span_eq_of_inside {P Q : Span D} (h1 : inside P Q) (h2 : inside Q P) : P = Q :=
  span_ext' (le_antisymm h2.1 h1.1) (le_antisymm h1.2 h2.2)

private theorem width_lt_of_inside' {P Q : Span D} (h : inside Q P) (hne : Q ≠ P) :
    width Q < width P := by
  have h1 := Fin.le_def.mp h.1
  have h2 := Fin.le_def.mp h.2
  have h3 := Fin.lt_def.mp (lo_lt_hi' Q)
  have h4 : lo P ≠ lo Q ∨ hi Q ≠ hi P := by
    by_contra hc
    push Not at hc
    exact hne (span_eq_of_inside h ⟨hc.1.ge, hc.2.ge⟩)
  unfold width
  rcases h4 with h4 | h4
  · have : (lo P).val ≠ (lo Q).val := fun e => h4 (Fin.ext e)
    omega
  · have : (hi Q).val ≠ (hi P).val := fun e => h4 (Fin.ext e)
    omega

/-- Two spans are nested or have disjoint interiors. -/
private theorem span_cases (P Q : Span D) :
    inside P Q ∨ inside Q P ∨ hi P ≤ lo Q ∨ hi Q ≤ lo P := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [inside, not_and_or, not_le] at h1 h2
  rcases lt_trichotomy (lo P) (lo Q) with hl | hl | hl
  · have hh : hi P < hi Q := h2.resolve_left (not_lt.mpr hl.le)
    exact no_interleave_v hl h3 hh P.2.2 Q.2.2
  · rcases h1 with h1 | h1
    · exact lt_irrefl _ (hl ▸ h1)
    · rcases h2 with h2 | h2
      · exact lt_irrefl _ (hl ▸ h2)
      · exact lt_asymm h1 h2
  · have hh : hi Q < hi P := h1.resolve_left (not_lt.mpr hl.le)
    exact no_interleave_v hl h4 hh Q.2.2 P.2.2

private theorem kid_inside {P R : Span D} (hR : R ∈ kids P) : inside R P := (mem_kids.mp hR).2.1

private theorem kid_ne {P R : Span D} (hR : R ∈ kids P) : R ≠ P := (mem_kids.mp hR).1

private theorem not_inside_kid {P R : Span D} (hR : R ∈ kids P) : ¬inside P R :=
  fun h => kid_ne hR (span_eq_of_inside (kid_inside hR) h)

private theorem kids_sep {P R R' : Span D} (hR : R ∈ kids P) (hR' : R' ∈ kids P)
    (hne : R ≠ R') : hi R ≤ lo R' ∨ hi R' ≤ lo R := by
  rcases span_cases R R' with h | h | h | h
  · rcases (mem_kids.mp hR).2.2 R' (kid_inside hR') h with h' | h'
    · exact (hne h'.symm).elim
    · exact (kid_ne hR' h').elim
  · rcases (mem_kids.mp hR').2.2 R (kid_inside hR) h with h' | h'
    · exact (hne h').elim
    · exact (kid_ne hR h').elim
  · exact Or.inl h
  · exact Or.inr h

/-- The vertices of the face of `P`: the endpoints of `P` and of its maximal proper subspans. -/
private def FaceVtx (P : Span D) (v : Fin (n + 1)) : Prop :=
  lo P ≤ v ∧ v ≤ hi P ∧ ∀ R ∈ kids P, ¬(lo R < v ∧ v < hi R)

private theorem faceVtx_lo (P : Span D) : FaceVtx P (lo P) :=
  ⟨le_rfl, (lo_lt_hi' P).le, fun _ hR h => not_le.mpr h.1 (kid_inside hR).1⟩

private theorem faceVtx_hi (P : Span D) : FaceVtx P (hi P) :=
  ⟨(lo_lt_hi' P).le, le_rfl, fun _ hR h => not_le.mpr h.2 (kid_inside hR).2⟩

private theorem faceVtx_kid_lo {P R : Span D} (hR : R ∈ kids P) : FaceVtx P (lo R) := by
  refine ⟨(kid_inside hR).1, (lo_lt_hi' R).le.trans (kid_inside hR).2, fun R' hR' h => ?_⟩
  by_cases e : R = R'
  · subst e
    exact lt_irrefl _ h.1
  · rcases kids_sep hR hR' e with h' | h'
    · exact not_lt.mpr h' (h.1.trans (lo_lt_hi' R))
    · exact not_lt.mpr h' h.2

private theorem faceVtx_kid_hi {P R : Span D} (hR : R ∈ kids P) : FaceVtx P (hi R) := by
  refine ⟨(kid_inside hR).1.trans (lo_lt_hi' R).le, (kid_inside hR).2, fun R' hR' h => ?_⟩
  by_cases e : R = R'
  · subst e
    exact lt_irrefl _ h.2
  · rcases kids_sep hR hR' e with h' | h'
    · exact not_lt.mpr h' h.1
    · exact not_lt.mpr h' ((lo_lt_hi' R).trans h.2)

/-- A nonunit span has a face vertex strictly inside it. -/
private theorem exists_mid {P : Span D} (hP : 1 < width P) :
    ∃ m, lo P < m ∧ m < hi P ∧ FaceVtx P m := by
  obtain ⟨R, hR⟩ : ∃ R, R ∈ kids P :=
    List.exists_mem_of_length_pos (by have := two_le_kids_length P hP; omega)
  rcases (kid_inside hR).1.lt_or_eq with h | h
  · exact ⟨lo R, h, (lo_lt_hi' R).trans_le (kid_inside hR).2, faceVtx_kid_lo hR⟩
  · refine ⟨hi R, by rw [h]; exact lo_lt_hi' R, lt_of_le_of_ne (kid_inside hR).2 fun e =>
      kid_ne hR (span_ext' h.symm e), faceVtx_kid_hi hR⟩

/-! ### Sides of the edges -/

/-- The side of the line of the span `Q`. -/
private noncomputable def sd (Q : Span D) (w : ℂ) : ℝ := cr (vtx (lo Q)) (vtx (hi Q)) w

open Classical in
/-- The side of `Q` containing the face of `P`. -/
private noncomputable def sgn (P Q : Span D) : ℝ := if inside P Q then 1 else -1

/-- The side of `Q`, oriented towards the face of `P`. -/
private noncomputable def hs (P Q : Span D) (w : ℂ) : ℝ := sgn P Q * sd Q w

private theorem isAff_sd (Q : Span D) : IsAff (sd Q) := isAff_cr _ _

private theorem isAff_hs (P Q : Span D) : IsAff (hs P Q) := (isAff_sd Q).const_mul (sgn P Q)

private theorem continuous_hs (P Q : Span D) : Continuous (hs P Q) :=
  continuous_const.mul (continuous_cr _ _)

private theorem sgn_ne_zero (P Q : Span D) : sgn P Q ≠ 0 := by
  unfold sgn
  split_ifs <;> norm_num

private theorem sgn_cases (P Q : Span D) : sgn P Q = 1 ∨ sgn P Q = -1 := by
  unfold sgn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sgn_pos {P Q : Span D} (h : inside P Q) : sgn P Q = 1 := by
  simp [sgn, h]

private theorem sgn_neg {P Q : Span D} (h : ¬inside P Q) : sgn P Q = -1 := by
  simp [sgn, h]

/-- Face vertices lie on the side of every edge containing the face. -/
private theorem hs_faceVtx_nonneg {P : Span D} {v : Fin (n + 1)} (hv : FaceVtx P v)
    (Q : Span D) : 0 ≤ hs P Q (vtx v) := by
  unfold hs sd
  by_cases hPQ : inside P Q
  · rw [sgn_pos hPQ, one_mul]
    exact cr_vtx_nonneg (hPQ.1.trans hv.1) (hv.2.1.trans hPQ.2)
  · rw [sgn_neg hPQ]
    have : cr (vtx (lo Q)) (vtx (hi Q)) (vtx v) ≤ 0 := by
      apply cr_vtx_nonpos (lo_lt_hi' Q)
      rcases span_cases P Q with h | h | h | h
      · exact (hPQ h).elim
      · have hne : Q ≠ P := fun e => hPQ (by rw [e]; exact inside_self P)
        obtain ⟨R, ⟨hR, hQR⟩, -⟩ := existsUnique_kid_containing h hne
        by_contra hc
        push Not at hc
        exact hv.2.2 R hR ⟨hQR.1.trans_lt hc.1, hc.2.trans_le hQR.2⟩
      · exact Or.inl (hv.2.1.trans h)
      · exact Or.inr (h.trans hv.1)
    linarith

private theorem hs_faceVtx_pos {P : Span D} {v : Fin (n + 1)} (hv : FaceVtx P v) (Q : Span D)
    (h1 : v ≠ lo Q) (h2 : v ≠ hi Q) : 0 < hs P Q (vtx v) := by
  refine lt_of_le_of_ne (hs_faceVtx_nonneg hv Q) (fun h => ?_)
  have h0 : sd Q (vtx v) = 0 := by
    unfold hs at h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact absurd h' (sgn_ne_zero P Q)
    · exact h'
  rcases eq_of_cr_vtx_eq_zero (lo_lt_hi' Q) h0 with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- A vertex weakly on the side of the face of `P` of every edge is a face vertex. -/
private theorem faceVtx_of_weak {P : Span D} {a : Fin (n + 1)}
    (h : ∀ Q, 0 ≤ hs P Q (vtx a)) : FaceVtx P a := by
  have hP := h P
  unfold hs sd at hP
  rw [sgn_pos (inside_self P), one_mul] at hP
  refine ⟨?_, ?_, fun R hR hc => ?_⟩
  · by_contra hc
    push Not at hc
    exact (cr_vtx_neg_left hc (lo_lt_hi' P)).not_ge hP
  · by_contra hc
    push Not at hc
    exact (cr_vtx_neg_right (lo_lt_hi' P) hc).not_ge hP
  · have hR' := h R
    unfold hs sd at hR'
    rw [sgn_neg (not_inside_kid hR)] at hR'
    have := cr_vtx_pos hc.1 hc.2
    linarith

/-! ### Cells -/

/-- The union of the edges of the dissection, in cut coordinates. -/
private noncomputable def kset (D : PolygonDissection n) : Set ℂ :=
  ⋃ Q : Span D, segment ℝ (vtx (lo Q)) (vtx (hi Q))

/-- The open face of the nonunit span `P`. -/
private noncomputable def cell (P : Span D) : Set ℂ :=
  {w | w ∈ pin n ∧ ∀ Q : Span D, 0 < hs P Q w}

private theorem edge_ne (hn : 2 ≤ n) {i j : Fin (n + 1)} (h : IsEdge D s(i, j)) : i ≠ j := by
  rintro rfl
  rcases h with ⟨k, hk⟩ | hd
  · rw [boundarySide, Sym2.eq_iff] at hk
    have hk' : k = k + 1 := by
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1.symm.trans h2
      · exact h2.symm.trans h1
    have hv := congrArg Fin.val hk'
    rw [Fin.val_add_one] at hv
    split_ifs at hv with hlast
    · rw [hlast, Fin.val_last] at hv
      omega
    · omega
  · exact (D.isDiagonal _ hd).1 (Sym2.mk_isDiag_iff.mpr rfl)

private theorem kset_eq (hn : 2 ≤ n) : toPlane (polygonDissectionCompact D) = kset D := by
  rw [toPlane_realization]
  ext z
  simp only [mem_ofPred_eq, kset, mem_iUnion]
  constructor
  · rintro ⟨i, j, hij, hz⟩
    have hne := edge_ne hn hij
    have hci : cutVertex (i - 1) = i := sub_add_cancel i 1
    have hcj : cutVertex (j - 1) = j := sub_add_cancel j 1
    have hab : i - 1 ≠ j - 1 := fun h => hne (by rw [← hci, ← hcj, h])
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨⟨(i - 1, j - 1), hlt, by rw [hci, hcj]; exact hij⟩, ?_⟩
      show z ∈ segment ℝ (vtx (i - 1)) (vtx (j - 1))
      simp only [vtx, hci, hcj]
      exact hz
    · refine ⟨⟨(j - 1, i - 1), hlt, by rw [hcj, hci, Sym2.eq_swap]; exact hij⟩, ?_⟩
      show z ∈ segment ℝ (vtx (j - 1)) (vtx (i - 1))
      rw [segment_symm]
      simp only [vtx, hci, hcj]
      exact hz
  · rintro ⟨Q, hz⟩
    exact ⟨cutVertex (lo Q), cutVertex (hi Q), Q.2.2, hz⟩

private theorem sd_ne_zero (hn : 2 ≤ n) {w : ℂ} (hw : w ∈ hullP n) (hK : w ∉ kset D)
    (Q : Span D) : sd Q w ≠ 0 := by
  intro h
  apply hK
  refine mem_iUnion.mpr ⟨Q, ?_⟩
  exact mem_segment_of_cr_eq_zero (norm_vtx _) (norm_vtx _)
    (fun e => (lo_lt_hi' Q).ne (vtx_injective hn e))
    (mem_closedBall_zero_iff.mp (hullP_subset_ball n hw)) h

private theorem cell_subset (P : Span D) : cell P ⊆ pin n \ kset D := by
  intro w hw
  refine ⟨hw.1, fun hK => ?_⟩
  obtain ⟨Q, hQ⟩ := mem_iUnion.mp hK
  have h := hw.2 Q
  unfold hs sd at h
  rw [cr_eq_zero_of_mem_segment hQ, mul_zero] at h
  exact lt_irrefl _ h

private theorem convex_cell (P : Span D) : Convex ℝ (cell P) := by
  have h1 : Convex ℝ (pin n) := (convex_convexHull ℝ _).interior
  intro x hx y hy u v hu hv huv
  exact ⟨h1 hx.1 hy.1 hu hv huv, fun Q => convex_pos (isAff_hs P Q) (hx.2 Q) (hy.2 Q) hu hv huv⟩

/-- The open face of `P` is the component of each of its points. -/
private theorem component_eq_cell (hn : 2 ≤ n) {P : Span D} {z : ℂ} (hz : z ∈ cell P) :
    connectedComponentIn (pin n \ kset D) z = cell P := by
  apply Subset.antisymm
  · intro w hw
    have hsub := connectedComponentIn_subset (pin n \ kset D) z
    have hzC := mem_connectedComponentIn (cell_subset P hz)
    refine ⟨(hsub hw).1, fun Q => ?_⟩
    by_contra hneg
    push Not at hneg
    obtain ⟨u, huC, hu0⟩ := isPreconnected_connectedComponentIn.intermediate_value hw hzC
      (continuous_hs P Q).continuousOn ⟨hneg, (hz.2 Q).le⟩
    apply sd_ne_zero hn (interior_subset (hsub huC).1) (hsub huC).2 Q
    unfold hs at hu0
    rcases mul_eq_zero.mp hu0 with h | h
    · exact absurd h (sgn_ne_zero P Q)
    · exact h
  · exact (convex_cell P).isPreconnected.subset_connectedComponentIn hz (cell_subset P)

/-- The open face of a nonunit span is nonempty. -/
private theorem cell_nonempty {P : Span D} (hP : 1 < width P) : (cell P).Nonempty := by
  obtain ⟨m, hm1, hm2, hm⟩ := exists_mid hP
  have hABC : 0 < cr (vtx (lo P)) (vtx (hi P)) (vtx m) := cr_vtx_pos hm1 hm2
  set A := vtx (lo P)
  set B := vtx (hi P)
  set C := vtx m
  set z : ℂ := (1 / 3 : ℝ) • (A + B + C) with hz
  have hcen : ∀ X Y : ℂ, cr X Y z = (cr X Y A + cr X Y B + cr X Y C) / 3 := by
    intro X Y
    simp only [hz, cr, Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im,
      smul_eq_mul]
    ring
  refine ⟨z, ?_, fun Q => ?_⟩
  · have hTo : IsOpen ({w | 0 < cr A B w} ∩ {w | 0 < cr B C w} ∩ {w | 0 < cr C A w}) :=
      ((isOpen_lt continuous_const (continuous_cr A B)).inter
        (isOpen_lt continuous_const (continuous_cr B C))).inter
        (isOpen_lt continuous_const (continuous_cr C A))
    have hTs : {w | 0 < cr A B w} ∩ {w | 0 < cr B C w} ∩ {w | 0 < cr C A w} ⊆ hullP n := by
      rintro w ⟨⟨h1, h2⟩, h3⟩
      refine convexHull_mono ?_ (mem_convexHull_of_cr_pos h1 h2 h3)
      rintro _ (rfl | rfl | rfl)
      · exact ⟨lo P, rfl⟩
      · exact ⟨hi P, rfl⟩
      · exact ⟨m, rfl⟩
    apply interior_maximal hTs hTo
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 < cr A B z
      rw [hcen, cr_left, cr_right]
      linarith
    · show 0 < cr B C z
      rw [hcen, cr_left, cr_right, cr_cycle]
      linarith
    · show 0 < cr C A z
      rw [hcen, cr_left, cr_right, cr_cycle, cr_cycle]
      linarith
  · have hlin : hs P Q z = (hs P Q A + hs P Q B + hs P Q C) / 3 := by
      unfold hs sd
      rw [hcen]
      ring
    have h1 := hs_faceVtx_nonneg (faceVtx_lo P) Q
    have h2 := hs_faceVtx_nonneg (faceVtx_hi P) Q
    have h3 := hs_faceVtx_nonneg hm Q
    have hstrict : 0 < hs P Q A ∨ 0 < hs P Q B ∨ 0 < hs P Q C := by
      by_cases e1 : lo P = lo Q ∨ lo P = hi Q
      · by_cases e2 : hi P = lo Q ∨ hi P = hi Q
        · right
          right
          have v1 := Fin.lt_def.mp hm1
          have v2 := Fin.lt_def.mp hm2
          have v3 := Fin.lt_def.mp (lo_lt_hi' Q)
          apply hs_faceVtx_pos hm Q <;> intro e <;> rcases e1 with e1 | e1 <;>
            rcases e2 with e2 | e2 <;> simp only [Fin.ext_iff] at e e1 e2 <;> omega
        · push Not at e2
          exact Or.inr (Or.inl (hs_faceVtx_pos (faceVtx_hi P) Q e2.1 e2.2))
      · push Not at e1
        exact Or.inl (hs_faceVtx_pos (faceVtx_lo P) Q e1.1 e1.2)
    rw [hlin]
    rcases hstrict with h | h | h <;> linarith

/-- Distinct nonunit spans have distinct open faces. -/
private theorem cell_inj {P P' : Span D} (hP : 1 < width P) (h : cell P = cell P') : P = P' := by
  obtain ⟨z, hz⟩ := cell_nonempty hP
  have hz' : z ∈ cell P' := h ▸ hz
  have key : ∀ {P₁ P₂ : Span D}, z ∈ cell P₁ → z ∈ cell P₂ → inside P₁ P₂ := by
    intro P₁ P₂ h1 h2
    have a := h1.2 P₂
    have b := h2.2 P₂
    unfold hs at a b
    rw [sgn_pos (inside_self P₂), one_mul] at b
    by_contra hc
    rw [sgn_neg hc] at a
    linarith
  exact span_eq_of_inside (key hz hz') (key hz' hz)

/-- Every point of the polygon off the dissection lies in the open face of a nonunit span. -/
private theorem exists_cell (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ pin n \ kset D) :
    ∃ P : Span D, 1 < width P ∧ z ∈ cell P := by
  classical
  have hzH : z ∈ hullP n := interior_subset hz.1
  have hne : ∀ Q : Span D, sd Q z ≠ 0 := sd_ne_zero hn hzH hz.2
  let S : Finset (Span D) := Finset.univ.filter (fun Q => 0 < sd Q z)
  have htop : Internal.top hn D ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine lt_of_le_of_ne (hull_nonneg (isAff_sd _) ?_ hzH) (hne _).symm
    rintro _ ⟨c, rfl⟩
    exact cr_vtx_nonneg (Fin.le_def.mpr (Nat.zero_le _)) (Fin.le_last c)
  obtain ⟨P, hPS, hmin⟩ := S.exists_min_image width ⟨_, htop⟩
  have hPpos : 0 < sd P z := (Finset.mem_filter.mp hPS).2
  have hcut := cut hn (lo_lt_hi' P) hzH hPpos
  have hP : 1 < width P := by
    by_contra hw
    push Not at hw
    have hle : sd P z ≤ 0 := by
      apply hull_nonpos (isAff_sd P) _ hzH
      rintro _ ⟨c, rfl⟩
      apply cr_vtx_nonpos (lo_lt_hi' P)
      by_contra hc
      push Not at hc
      have h1 := Fin.lt_def.mp hc.1
      have h2 := Fin.lt_def.mp hc.2
      unfold width at hw
      omega
    linarith
  refine ⟨P, hP, hz.1, fun Q => ?_⟩
  unfold hs
  by_cases hPQ : inside P Q
  · rw [sgn_pos hPQ, one_mul]
    refine lt_of_le_of_ne (hull_nonneg (isAff_sd Q) ?_ hcut) (hne Q).symm
    rintro _ ⟨c, hc, rfl⟩
    exact cr_vtx_nonneg (hPQ.1.trans hc.1) (hc.2.trans hPQ.2)
  · rw [sgn_neg hPQ]
    have hle : sd Q z ≤ 0 := by
      rcases span_cases P Q with h | h | h | h
      · exact (hPQ h).elim
      · by_contra hpos
        push Not at hpos
        have hQS : Q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        have h1 := hmin Q hQS
        have hQP : Q ≠ P := fun e => hPQ (by rw [e]; exact inside_self P)
        have h2 := width_lt_of_inside' h hQP
        omega
      · apply hull_nonpos (isAff_sd Q) _ hcut
        rintro _ ⟨c, hc, rfl⟩
        exact cr_vtx_nonpos (lo_lt_hi' Q) (Or.inl (hc.2.trans h))
      · apply hull_nonpos (isAff_sd Q) _ hcut
        rintro _ ⟨c, hc, rfl⟩
        exact cr_vtx_nonpos (lo_lt_hi' Q) (Or.inr (h.trans hc.1))
    have := lt_of_le_of_ne hle (hne Q)
    linarith

/-! ### Degree -/

/-- The chord of a span. -/
private noncomputable def chordOf (Q : Span D) : Set ℂ := segment ℝ (vtx (lo Q)) (vtx (hi Q))

private theorem chordOf_injective (hn : 2 ≤ n) : Function.Injective (chordOf (D := D)) := by
  intro Q Q' h
  have hmem : ∀ {x : Fin (n + 1)}, vtx x ∈ chordOf Q' → x = lo Q' ∨ x = hi Q' := by
    intro x hx
    rcases BrownianAux.endpoint_mem_segment_of_norm_one (norm_vtx _) (norm_vtx _) (norm_vtx _)
      hx with e | e
    · exact Or.inl (vtx_injective hn e)
    · exact Or.inr (vtx_injective hn e)
  have h1 : vtx (lo Q) ∈ chordOf Q' := by
    rw [← h]
    exact left_mem_segment ℝ _ _
  have h2 : vtx (hi Q) ∈ chordOf Q' := by
    rw [← h]
    exact right_mem_segment ℝ _ _
  have v1 := Fin.lt_def.mp (lo_lt_hi' Q)
  have v2 := Fin.lt_def.mp (lo_lt_hi' Q')
  apply span_ext' <;> apply Fin.ext <;> rcases hmem h1 with e1 | e1 <;>
    rcases hmem h2 with e2 | e2 <;> simp only [Fin.ext_iff] at e1 e2 <;> omega

private theorem closure_cell_subset (P : Span D) :
    closure (cell P) ⊆ {w | ∀ Q, 0 ≤ hs P Q w} := by
  refine closure_minimal (fun w hw Q => (hw.2 Q).le) ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun Q => isClosed_le continuous_const (continuous_hs P Q)

private theorem mem_closure_cell {P : Span D} {z w : ℂ} (hz : z ∈ cell P) (hw : w ∈ hullP n)
    (hwQ : ∀ Q, 0 ≤ hs P Q w) : w ∈ closure (cell P) := by
  let g : ℝ → ℂ := fun t => (1 - t) • z + t • w
  have hg : Continuous g := by fun_prop
  have hsub : g '' Ico 0 1 ⊆ cell P := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, fun Q => ?_⟩
    · exact (convex_convexHull ℝ _).combo_interior_closure_mem_interior hz.1
        (subset_closure hw) (by linarith [ht.2]) ht.1 (by ring)
    · show 0 < hs P Q ((1 - t) • z + t • w)
      rw [isAff_hs P Q z w (1 - t) t (by ring)]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [ht.2]) (hz.2 Q))
        (mul_nonneg ht.1 (hwQ Q))
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have h := mem_closure_image hg.continuousAt h1
  have hg1 : g 1 = w := by simp [g]
  rw [hg1] at h
  exact closure_mono hsub h

/-- A chord between two vertices that lies in the dissection and in the closed face of `P` is
`P` or a maximal proper subspan of `P`. -/
private theorem chordOf_mem {P : Span D} {a b : Fin (n + 1)} (hab : a < b)
    (hweak : ∀ w ∈ segment ℝ (vtx a) (vtx b), ∀ Q, 0 ≤ hs P Q w)
    (hK : segment ℝ (vtx a) (vtx b) ⊆ kset D) :
    ∃ Q : Span D, (Q = P ∨ Q ∈ kids P) ∧ lo Q = a ∧ hi Q = b := by
  have ha := faceVtx_of_weak (hweak _ (left_mem_segment ℝ _ _))
  have hb := faceVtx_of_weak (hweak _ (right_mem_segment ℝ _ _))
  have hm : (1 / 2 : ℝ) • vtx a + (1 / 2 : ℝ) • vtx b ∈ segment ℝ (vtx a) (vtx b) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨Q, hQ⟩ := mem_iUnion.mp (hK hm)
  have h0 : sd Q ((1 / 2 : ℝ) • vtx a + (1 / 2 : ℝ) • vtx b) = 0 := cr_eq_zero_of_mem_segment hQ
  rw [isAff_sd Q _ _ _ _ (by norm_num)] at h0
  have hsa := hs_faceVtx_nonneg ha Q
  have hsb := hs_faceVtx_nonneg hb Q
  unfold hs at hsa hsb
  have hza : sd Q (vtx a) = 0 ∧ sd Q (vtx b) = 0 := by
    rcases sgn_cases P Q with e | e
    · rw [e] at hsa hsb
      constructor <;> linarith
    · rw [e] at hsa hsb
      constructor <;> linarith
  have hQa := eq_of_cr_vtx_eq_zero (lo_lt_hi' Q) hza.1
  have hQb := eq_of_cr_vtx_eq_zero (lo_lt_hi' Q) hza.2
  have hlo : lo Q = a ∧ hi Q = b := by
    have v0 := Fin.lt_def.mp hab
    have v1 := Fin.lt_def.mp (lo_lt_hi' Q)
    rcases hQa with e1 | e1 <;> rcases hQb with e2 | e2 <;> simp only [Fin.ext_iff] at e1 e2 <;>
      first
      | exact ⟨Fin.ext e1.symm, Fin.ext e2.symm⟩
      | omega
  refine ⟨Q, ?_, hlo⟩
  have hQP : inside Q P := ⟨by rw [hlo.1]; exact ha.1, by rw [hlo.2]; exact hb.2.1⟩
  by_cases e : Q = P
  · exact Or.inl e
  · right
    obtain ⟨R, ⟨hR, hQR⟩, -⟩ := existsUnique_kid_containing hQP e
    have hRa : lo R ≤ a := by rw [← hlo.1]; exact hQR.1
    have hRb : b ≤ hi R := by rw [← hlo.2]; exact hQR.2
    have h1 : lo R = a := by
      by_contra hne
      exact ha.2.2 R hR ⟨lt_of_le_of_ne hRa hne, hab.trans_le hRb⟩
    have h2 : hi R = b := by
      by_contra hne
      exact hb.2.2 R hR ⟨by rw [h1]; exact hab, lt_of_le_of_ne hRb (Ne.symm hne)⟩
    rw [span_ext' (hlo.1.trans h1.symm) (hlo.2.trans h2.symm)]
    exact hR

private theorem degree_set (hn : 2 ≤ n) {P : Span D} (hP : 1 < width P) :
    {e : Set ℂ | ∃ x ∈ range (vtx (n := n)), ∃ y ∈ range (vtx (n := n)),
        x ≠ y ∧ e = segment ℝ x y ∧ e ⊆ kset D ∩ closure (cell P)} =
      chordOf '' {Q | Q = P ∨ Q ∈ kids P} := by
  obtain ⟨z, hz⟩ := cell_nonempty hP
  ext e
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, rfl, hsub⟩
    have hweak : ∀ w ∈ segment ℝ (vtx a) (vtx b), ∀ Q, 0 ≤ hs P Q w :=
      fun w hw => closure_cell_subset P (hsub hw).2
    have hK : segment ℝ (vtx a) (vtx b) ⊆ kset D := fun w hw => (hsub hw).1
    have hab' : a ≠ b := fun h => hab (by rw [h])
    rcases lt_or_gt_of_ne hab' with h | h
    · obtain ⟨Q, hQ, h1, h2⟩ := chordOf_mem h hweak hK
      exact ⟨Q, hQ, by rw [chordOf, h1, h2]⟩
    · rw [segment_symm] at hweak hK
      obtain ⟨Q, hQ, h1, h2⟩ := chordOf_mem h hweak hK
      exact ⟨Q, hQ, by rw [chordOf, h1, h2, segment_symm]⟩
  · rintro ⟨Q, hQ, rfl⟩
    have hv : FaceVtx P (lo Q) ∧ FaceVtx P (hi Q) := by
      rcases hQ with e | hQ
      · rw [e]
        exact ⟨faceVtx_lo P, faceVtx_hi P⟩
      · exact ⟨faceVtx_kid_lo hQ, faceVtx_kid_hi hQ⟩
    refine ⟨vtx (lo Q), mem_range_self _, vtx (hi Q), mem_range_self _,
      fun e => (lo_lt_hi' Q).ne (vtx_injective hn e), rfl, fun w hw => ⟨mem_iUnion.mpr ⟨Q, hw⟩, ?_⟩⟩
    apply mem_closure_cell hz
    · exact segment_subset_convexHull (s := range vtx) (mem_range_self _) (mem_range_self _) hw
    · intro Q'
      obtain ⟨u, v, hu, hv', huv, rfl⟩ := hw
      rw [isAff_hs P Q' _ _ u v huv]
      exact add_nonneg (mul_nonneg hu (hs_faceVtx_nonneg hv.1 Q'))
        (mul_nonneg hv' (hs_faceVtx_nonneg hv.2 Q'))

private theorem degree_cell (hn : 2 ≤ n) {P : Span D} (hP : 1 < width P) :
    polygonFaceDegree (n + 1) (toPlane (polygonDissectionCompact D)) (cell P) =
      (kids P).length + 1 := by
  classical
  unfold polygonFaceDegree
  rw [paper_vtx, kset_eq hn, degree_set hn hP,
    Set.ncard_image_of_injective _ (chordOf_injective hn)]
  have h : {Q : Span D | Q = P ∨ Q ∈ kids P} = ↑(insert P (kids P).toFinset) := by
    ext Q
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_insert_of_notMem,
    List.toFinset_card_of_nodup (nodup_kids P)]
  intro h'
  exact kid_ne (List.mem_toFinset.mp h') rfl

/-! ### Faces -/

private theorem polygonFaces_eq (hn : 2 ≤ n) :
    polygonFaces (n + 1) (toPlane (polygonDissectionCompact D)) =
      {f | ∃ z ∈ pin n \ kset D, f = connectedComponentIn (pin n \ kset D) z} := by
  unfold polygonFaces
  rw [paper_vtx, kset_eq hn]
  rfl

private theorem exists_span_of_face (hn : 2 ≤ n) {F : Finset (Dart n)}
    (hF : F ∈ BGW.Combinatorics.Dissection.faces D) :
    ∃ P : Span D, 1 < width P ∧ faceOf D (back P) = F := by
  obtain ⟨d, hdF⟩ := nonempty_of_mem_faces hF
  have hd := mem_darts_of_mem_faces hF hdF
  obtain ⟨P, ⟨hP, hdP⟩, -⟩ := existsUnique_span_of_dart hn d hd
  refine ⟨P, hP, ?_⟩
  have hmem : faceOf D (back P) ∈ BGW.Combinatorics.Dissection.faces D :=
    BGW.Combinatorics.Dissection.mem_faces.mpr ⟨back P, (back_mem_darts hn D P).mpr hP, rfl⟩
  apply eq_of_mem_faces_of_mem_inter hmem hF _ hdF
  rw [faceOf_back hn D P hP]
  exact List.mem_toFinset.mpr hdP

private theorem span_eq_of_faceOf (hn : 2 ≤ n) {P P' : Span D} (hP : 1 < width P)
    (hP' : 1 < width P') (h : faceOf D (back P) = faceOf D (back P')) : P = P' := by
  have hmem : back P ∈ (cycle P').toFinset := by
    rw [← faceOf_back hn D P' hP', ← h, faceOf_back hn D P hP]
    exact List.mem_toFinset.mpr (back_mem_cycle_iff.mpr rfl)
  exact back_mem_cycle_iff.mp (List.mem_toFinset.mp hmem)

/-- The open face attached to a next-dart orbit. -/
private noncomputable def faceCell (D : PolygonDissection n) (F : Finset (Dart n)) : Set ℂ :=
  ⋃ (P : Span D) (_ : 1 < width P ∧ faceOf D (back P) = F), cell P

private theorem faceCell_eq (hn : 2 ≤ n) {P : Span D} (hP : 1 < width P) :
    faceCell D (faceOf D (back P)) = cell P := by
  ext w
  simp only [faceCell, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨P', ⟨hP', hF⟩, hw⟩
    rwa [span_eq_of_faceOf hn hP' hP hF] at hw
  · intro hw
    exact ⟨P, ⟨hP, rfl⟩, hw⟩

/-- **Definition 1.1** (faces and degrees). The faces of `Dn` (next-dart orbits) correspond
bijectively to the connected components of the complement of the dissection inside the polygon,
and `faceDegree` is the number of sides surrounding the face. -/
theorem main {n : ℕ} (hn : 2 ≤ n) (Dn : PolygonDissection n) :
    ∃ φ : Finset (Dart n) → Set ℂ,
      Set.BijOn φ (BGW.Combinatorics.Dissection.faces Dn : Set (Finset (Dart n)))
          (polygonFaces (n + 1) (toPlane (polygonDissectionCompact Dn))) ∧
        ∀ F ∈ BGW.Combinatorics.Dissection.faces Dn,
          faceDegree F = polygonFaceDegree (n + 1) (toPlane (polygonDissectionCompact Dn)) (φ F) := by
  refine ⟨faceCell Dn, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro F hF
    obtain ⟨P, hP, rfl⟩ := exists_span_of_face hn (Finset.mem_coe.mp hF)
    rw [faceCell_eq hn hP, polygonFaces_eq hn]
    obtain ⟨z, hz⟩ := cell_nonempty hP
    exact ⟨z, cell_subset P hz, (component_eq_cell hn hz).symm⟩
  · intro F hF G hG h
    obtain ⟨P, hP, rfl⟩ := exists_span_of_face hn (Finset.mem_coe.mp hF)
    obtain ⟨Q, hQ, rfl⟩ := exists_span_of_face hn (Finset.mem_coe.mp hG)
    rw [faceCell_eq hn hP, faceCell_eq hn hQ] at h
    rw [cell_inj hP h]
  · intro f hf
    rw [polygonFaces_eq hn] at hf
    obtain ⟨z, hz, rfl⟩ := hf
    obtain ⟨P, hP, hzP⟩ := exists_cell hn hz
    refine ⟨faceOf Dn (back P), ?_, ?_⟩
    · exact Finset.mem_coe.mpr (BGW.Combinatorics.Dissection.mem_faces.mpr
        ⟨back P, (back_mem_darts hn Dn P).mpr hP, rfl⟩)
    · rw [faceCell_eq hn hP, component_eq_cell hn hzP]
  · intro F hF
    obtain ⟨P, hP, rfl⟩ := exists_span_of_face hn hF
    rw [faceCell_eq hn hP, faceDegree_back hn Dn P hP, degree_cell hn hP]

end StableLaminations.Proofs.Numbered.Definition1_1Faces
