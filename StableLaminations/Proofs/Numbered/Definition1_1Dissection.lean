module

public import StableLaminations.DefsAux
public import BGW.Laminations.ChordCrossing

/-!
# Proof of `StableLaminations.definition_1_1_dissection`

Normalized pairs of finite vertices identify combinatorial crossing with geometric crossing.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Fin.NatCast

namespace StableLaminations.Proofs.Numbered.Definition1_1Dissection

open StableLaminations
open BGW.Laminations.BrownianAux

private theorem image_chord (a b : unitInterval) :
    Subtype.val '' chord a b = segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hball : z ∈ ClosedDisk := (convex_closedBall (0 : ℂ) 1).segment_subset
      (boundaryPoint a).property (boundaryPoint b).property hz
    exact ⟨⟨z, hball⟩, hz, rfl⟩

private noncomputable def time {n : ℕ} (a : Fin (n + 1)) : unitInterval := polygonVertexTime a

private theorem time_lt {n : ℕ} {a b : Fin (n + 1)} (hab : a < b) : time a < time b := by
  apply Subtype.mk_lt_mk.mpr
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  exact_mod_cast hab

private theorem time_lt_iff {n : ℕ} {a b : Fin (n + 1)} : time a < time b ↔ a < b := by
  constructor
  · intro h
    have h' : (a.val : ℝ) / (n + 1) < (b.val : ℝ) / (n + 1) := h
    have : (a.val : ℝ) < b.val := (div_lt_div_iff_of_pos_right (by positivity)).mp h'
    exact_mod_cast this
  · exact time_lt

private theorem time_sub_lt_one {n : ℕ} {a b : Fin (n + 1)} (hab : a < b) :
    (time b : ℝ) - time a < 1 := by
  change (b.val : ℝ) / (n + 1) - (a.val : ℝ) / (n + 1) < 1
  have hb : b.val < n + 1 := b.isLt
  have ha : 0 ≤ (a.val : ℝ) := by positivity
  have hb' : b.val - a.val < n + 1 := by omega
  rw [div_sub_div_same, ← Nat.cast_sub (Nat.le_of_lt hab)]
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast hb'

private theorem neg_time_mem_segment_of_norm_one {n : ℕ} {a b : Fin (n + 1)} {z : ℂ}
    (hz : ‖z‖ = 1) (h : z ∈ segment ℝ (boundaryPoint (time a) : ℂ) (boundaryPoint (time b) : ℂ)) :
    z = (boundaryPoint (time a) : ℂ) ∨ z = (boundaryPoint (time b) : ℂ) :=
  endpoint_mem_segment_of_norm_one (norm_boundaryPoint _) (norm_boundaryPoint _) hz h

private theorem boundaryPoint_time_injective {a b : unitInterval}
    (ha : (a : ℝ) < 1) (hb : (b : ℝ) < 1)
    (h : (boundaryPoint a : ℂ) = boundaryPoint b) : a = b := by
  have hsub : Circle.exp (-2 * Real.pi * (a : ℝ)) =
      Circle.exp (-2 * Real.pi * (b : ℝ)) := by
    apply Subtype.ext
    change Complex.exp (((-2 * Real.pi * (a : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-2 * Real.pi * (b : ℝ) : ℝ) : ℂ) * Complex.I)
    convert h using 1 <;> push_cast <;> ring_nf <;>
      simp only [boundaryPoint] <;> ring_nf
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hsub
  have hk0 : k = 0 := by
    have ha0 : 0 ≤ (a : ℝ) := a.2.1
    have hb0 : 0 ≤ (b : ℝ) := b.2.1
    have hklt : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := by
      have hpi := Real.pi_pos
      constructor <;> nlinarith
    have hklt' : -1 < k ∧ k < 1 := by exact_mod_cast hklt
    omega
  rw [hk0] at hk
  simp at hk
  apply Subtype.ext
  have hpi := Real.pi_pos
  nlinarith

private theorem time_lt_one {n : ℕ} (a : Fin (n + 1)) : (time a : ℝ) < 1 := by
  change (a.val : ℝ) / (n + 1) < 1
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast a.isLt

private theorem time_ne_of_lt {n : ℕ} {a b : Fin (n + 1)} (hab : a < b) :
    (boundaryPoint (time a) : ℂ) ≠ boundaryPoint (time b) := by
  intro h
  have heq := boundaryPoint_time_injective (a := time a) (b := time b)
    (time_lt_one a) (time_lt_one b) h
  exact (ne_of_lt (time_lt hab)) heq

private theorem time_zero {n : ℕ} : time (n := n) 0 = 0 := by
  apply Subtype.ext
  simp [time, polygonVertexTime]

private theorem nonCrossingPair_congr_left {n : ℕ} {a b x y : Fin (n + 1)}
    {q : unitInterval × unitInterval} (h : s(a, b) = s(x, y))
    (hp : NonCrossingPair (time a, time b) q) : NonCrossingPair (time x, time y) q := by
  have he := Sym2.eq_iff.mp h
  clear h
  rcases he with ⟨rfl, rfl⟩ | ⟨hay, hbx⟩
  · exact hp
  · subst a
    subst b
    exact nonCrossingPair_swap_left hp

private theorem nonCrossingPair_congr_right {n : ℕ} {a b x y : Fin (n + 1)}
    {q : unitInterval × unitInterval} (h : s(a, b) = s(x, y))
    (hp : NonCrossingPair q (time a, time b)) : NonCrossingPair q (time x, time y) := by
  have he := Sym2.eq_iff.mp h
  clear h
  rcases he with ⟨rfl, rfl⟩ | ⟨hay, hbx⟩
  · exact hp
  · subst a
    subst b
    exact nonCrossingPair_swap_right hp

/-- Crossing of sorted chords is precisely failure of the library's noncrossing predicate. -/
private theorem cross_iff_not_nonCrossingPair {n : ℕ} {a b c d : Fin (n + 1)}
    (hab : a < b) (hcd : c < d) :
    Cross s(a, b) s(c, d) ↔
      ¬ NonCrossingPair (time a, time b) (time c, time d) := by
  constructor
  · intro hc hn
    obtain ⟨x, y, z, w, h⟩ := cross_iff_strictlyAlternating.mp hc
    have hnot : ¬ NonCrossingPair (time x, time z) (time y, time w) :=
      not_nonCrossingPair_of_alternating (time_lt h.1.1) (time_lt h.1.2.1) (time_lt h.1.2.2)
        (time_sub_lt_one (h.1.1.trans h.1.2.1 |>.trans h.1.2.2))
    apply hnot
    apply h.2.elim
    · intro hp
      exact nonCrossingPair_congr_right hp.2 (nonCrossingPair_congr_left hp.1 hn)
    · intro hp
      exact nonCrossingPair_comm
        (nonCrossingPair_congr_right hp.2 (nonCrossingPair_congr_left hp.1 hn))
  · intro h
    have hne : chord (time a) (time b) ≠ chord (time c) (time d) := by
      intro heq
      exact h (Or.inl heq)
    have hnd : ¬ Disjoint (openChord (time a) (time b)) (openChord (time c) (time d)) := by
      intro hd
      exact h (Or.inr hd)
    obtain ⟨z, hzab, hzcd⟩ := Set.not_disjoint_iff.mp hnd
    rcases chord_eq_or_alternating_of_mem_openChord (time_lt hab) (time_sub_lt_one hab)
      (time_lt hcd) (time_sub_lt_one hcd) hzab hzcd with heq | horder | horder
    · exact (hne heq).elim
    · rw [cross_iff_strictlyAlternating]
      exact ⟨a, c, b, d, ⟨time_lt_iff.mp horder.1, time_lt_iff.mp horder.2.1,
        time_lt_iff.mp horder.2.2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rw [cross_iff_strictlyAlternating]
      exact ⟨c, a, d, b, ⟨time_lt_iff.mp horder.1, time_lt_iff.mp horder.2.1,
        time_lt_iff.mp horder.2.2⟩, Or.inr ⟨rfl, rfl⟩⟩

private theorem segment_endpoint_sets_eq {A B C D : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hD : ‖D‖ = 1)
    (hAB : A ≠ B) (hCD : C ≠ D) (hseg : segment ℝ A B = segment ℝ C D) :
    ({A, B} : Set ℂ) = {C, D} := by
  have hA' : A = C ∨ A = D := endpoint_mem_segment_of_norm_one hC hD hA (by
    rw [← hseg]
    exact left_mem_segment ℝ A B)
  have hB' : B = C ∨ B = D := endpoint_mem_segment_of_norm_one hC hD hB (by
    rw [← hseg]
    exact right_mem_segment ℝ A B)
  have hC' : C = A ∨ C = B := endpoint_mem_segment_of_norm_one hA hB hC (by
    rw [hseg]
    exact left_mem_segment ℝ C D)
  have hD' : D = A ∨ D = B := endpoint_mem_segment_of_norm_one hA hB hD (by
    rw [hseg]
    exact right_mem_segment ℝ C D)
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  aesop

/-- For sorted nondegenerate chords, noncrossing is the frozen segment-intersection condition. -/
private theorem nonCrossingPair_iff_segment_inter {n : ℕ} {a b c d : Fin (n + 1)}
    (hab : a < b) (hcd : c < d) (hef : s(a, b) ≠ s(c, d)) :
    NonCrossingPair (time a, time b) (time c, time d) ↔
      segment ℝ (boundaryPoint (time a) : ℂ) (boundaryPoint (time b) : ℂ) ∩
          segment ℝ (boundaryPoint (time c) : ℂ) (boundaryPoint (time d) : ℂ) ⊆
        ({(boundaryPoint (time a) : ℂ), (boundaryPoint (time b) : ℂ)} : Set ℂ) ∩
          {(boundaryPoint (time c) : ℂ), (boundaryPoint (time d) : ℂ)} := by
  have habpt := time_ne_of_lt hab
  have hcdpt := time_ne_of_lt hcd
  constructor
  · rintro (heq | hdisj) z hz
    · have hseg : segment ℝ (boundaryPoint (time a) : ℂ) (boundaryPoint (time b) : ℂ) =
          segment ℝ (boundaryPoint (time c) : ℂ) (boundaryPoint (time d) : ℂ) := by
        simpa only [image_chord] using congrArg (Subtype.val '' ·) heq
      have hsets := segment_endpoint_sets_eq (norm_boundaryPoint _) (norm_boundaryPoint _)
        (norm_boundaryPoint _) (norm_boundaryPoint _) habpt hcdpt hseg
      have hedge : s(a, b) = s(c, d) := by
        have ha : (boundaryPoint (time a) : ℂ) ∈
            ({(boundaryPoint (time c) : ℂ), (boundaryPoint (time d) : ℂ)} : Set ℂ) := by
          rw [← hsets]
          simp
        have hb : (boundaryPoint (time b) : ℂ) ∈
            ({(boundaryPoint (time c) : ℂ), (boundaryPoint (time d) : ℂ)} : Set ℂ) := by
          rw [← hsets]
          simp
        have hc : (boundaryPoint (time c) : ℂ) ∈
            ({(boundaryPoint (time a) : ℂ), (boundaryPoint (time b) : ℂ)} : Set ℂ) := by
          rw [hsets]
          simp
        have hd : (boundaryPoint (time d) : ℂ) ∈
            ({(boundaryPoint (time a) : ℂ), (boundaryPoint (time b) : ℂ)} : Set ℂ) := by
          rw [hsets]
          simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
        have hinj : ∀ {x y : Fin (n + 1)},
            (boundaryPoint (time x) : ℂ) = boundaryPoint (time y) → x = y := by
          intro x y hxy
          have ht := boundaryPoint_time_injective (time_lt_one x) (time_lt_one y) hxy
          apply le_antisymm <;> by_contra! hlt
          · exact (ne_of_gt (time_lt (show y < x by omega))) ht
          · exact (ne_of_lt (time_lt (show x < y by omega))) ht
        have ha' : a = c ∨ a = d := ha.imp hinj hinj
        have hb' : b = c ∨ b = d := hb.imp hinj hinj
        have hc' : c = a ∨ c = b := hc.imp hinj hinj
        have hd' : d = a ∨ d = b := hd.imp hinj hinj
        clear ha hb hc hd hinj hz z heq hseg hsets habpt hcdpt
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
          rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
        all_goals
          apply (Sym2.eq_iff).mpr
          first
          | exact Or.inl ⟨by assumption, by assumption⟩
          | exact Or.inr ⟨by assumption, by assumption⟩
          | (exfalso; omega)
      exact (hef hedge).elim
    · by_cases hza : z ∈ ({(boundaryPoint (time a) : ℂ),
          (boundaryPoint (time b) : ℂ)} : Set ℂ)
      · have hnorm : ‖z‖ = 1 := by
          rcases hza with hza | hza
          · rw [hza]
            exact norm_boundaryPoint _
          · rw [hza]
            exact norm_boundaryPoint _
        exact ⟨hza, neg_time_mem_segment_of_norm_one hnorm hz.2⟩
      · have hzb : z ∈ ({(boundaryPoint (time c) : ℂ),
            (boundaryPoint (time d) : ℂ)} : Set ℂ) := by
          by_contra hn
          have hzopen1 : z ∈ openSegment ℝ (boundaryPoint (time a) : ℂ)
              (boundaryPoint (time b) : ℂ) :=
            mem_openSegment_of_ne_left_right (fun he => hza (he ▸ by simp))
              (fun he => hza (he ▸ by simp)) hz.1
          have hzopen2 : z ∈ openSegment ℝ (boundaryPoint (time c) : ℂ)
              (boundaryPoint (time d) : ℂ) :=
            mem_openSegment_of_ne_left_right (fun he => hn (he ▸ by simp))
              (fun he => hn (he ▸ by simp)) hz.2
          have hball : z ∈ ClosedDisk := (convex_closedBall (0 : ℂ) 1).segment_subset
            (boundaryPoint (time a)).property (boundaryPoint (time b)).property hz.1
          let w : ClosedDisk := ⟨z, hball⟩
          have hwab : w ∈ openChord (time a) (time b) := hzopen1
          have hwcd : w ∈ openChord (time c) (time d) := hzopen2
          exact (Set.disjoint_left.mp hdisj hwab hwcd).elim
        have hnorm : ‖z‖ = 1 := by
          rcases hzb with hzb | hzb
          · rw [hzb]
            exact norm_boundaryPoint _
          · rw [hzb]
            exact norm_boundaryPoint _
        exact (hza (neg_time_mem_segment_of_norm_one hnorm hz.1)).elim
  · intro hsub
    by_cases heq : chord (time a) (time b) = chord (time c) (time d)
    · exact Or.inl heq
    · apply Or.inr
      rw [Set.disjoint_left]
      intro z hzab hzcd
      have hzmem : (z : ℂ) ∈ segment ℝ (boundaryPoint (time a) : ℂ) (boundaryPoint (time b) : ℂ) ∩
          segment ℝ (boundaryPoint (time c) : ℂ) (boundaryPoint (time d) : ℂ) :=
        ⟨openSegment_subset_segment ℝ _ _ hzab, openSegment_subset_segment ℝ _ _ hzcd⟩
      have hzends := hsub hzmem
      rcases hzends.1 with hza | hzb
      · change (z : ℂ) ∈ openSegment ℝ (boundaryPoint (time a) : ℂ)
          (boundaryPoint (time b) : ℂ) at hzab
        rw [hza] at hzab
        exact habpt ((left_mem_openSegment_iff (𝕜 := ℝ)).mp hzab)
      · change (z : ℂ) ∈ openSegment ℝ (boundaryPoint (time a) : ℂ)
          (boundaryPoint (time b) : ℂ) at hzab
        rw [hzb] at hzab
        exact habpt ((right_mem_openSegment_iff (𝕜 := ℝ)).mp hzab)

/-- The paper's counterclockwise vertex indexed by `-a` is the library vertex indexed by `a`. -/
private theorem polygonVertex_neg {n : ℕ} (a : Fin (n + 1)) :
    polygonVertex (n + 1) (-a).val = (boundaryPoint (time a) : ℂ) := by
  by_cases ha : a = 0
  · subst a
    simp [polygonVertex, boundaryPoint, time, polygonVertexTime]
  · have hval : (-a).val = n + 1 - a.val := by
      simp [Fin.val_neg, ha]
    rw [hval]
    calc
      polygonVertex (n + 1) (n + 1 - a.val) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((n + 1 - a.val : ℕ) : ℂ) / (n + 1 : ℂ)) := by
          simp only [polygonVertex, Nat.cast_add, Nat.cast_one]
      _ = Complex.exp (2 * Real.pi * Complex.I +
          -2 * Real.pi * Complex.I * (((a.val : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ)) := by
        congr 1
        push_cast
        rw [Nat.cast_sub (by omega : a.val ≤ n + 1)]
        field_simp
        push_cast
        ring
      _ = Complex.exp (-2 * Real.pi * Complex.I *
          (((a.val : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ)) := by
        rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      _ = (boundaryPoint (time a) : ℂ) := rfl

noncomputable def clockVertex {n : ℕ} (k : ℕ) : Fin (n + 1) :=
  ⟨k % (n + 1), Nat.mod_lt _ (by omega)⟩

private theorem clockVertex_of_lt {n : ℕ} {k : ℕ} (hk : k < n + 1) :
    (clockVertex (n := n) k).val = k := by
  simp [clockVertex, Nat.mod_eq_of_lt hk]

private theorem clockVertex_injective_on_lt {n : ℕ} {j k : ℕ}
    (hj : j < n + 1) (hk : k < n + 1)
    (h : clockVertex (n := n) j = clockVertex k) : j = k := by
  have := congrArg Fin.val h
  simpa only [clockVertex_of_lt hj, clockVertex_of_lt hk] using this

private theorem clockVertex_val {n : ℕ} (a : Fin (n + 1)) :
    clockVertex a.val = a := by
  apply Fin.ext
  exact clockVertex_of_lt a.isLt

private theorem neg_clockVertex_val {n : ℕ} {k : ℕ} (hk : k < n + 1) :
    (-clockVertex (n := n) k).val = if k = 0 then 0 else n + 1 - k := by
  by_cases hk0 : k = 0
  · subst k
    simp [clockVertex]
  · have hv : clockVertex (n := n) k ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp [clockVertex_of_lt hk] at this
      omega
    simp [Fin.val_neg, hv, clockVertex_of_lt hk, hk0]

private theorem polygonVertex_clockVertex {n : ℕ} {k : ℕ} (hk : k < n + 1) :
    polygonVertex (n + 1) k = (boundaryPoint (time (-clockVertex (n := n) k)) : ℂ) := by
  have h := polygonVertex_neg (-clockVertex (n := n) k)
  rw [neg_neg, clockVertex_of_lt hk] at h
  exact h

private theorem val_add_one_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    (i + 1).val = if i.val = n then 0 else i.val + 1 := by
  have h1 : (1 : Fin (n + 1)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  by_cases hi : i.val = n
  · simp only [hi, ite_true]
    rw [Fin.val_add, h1, hi]
    exact Nat.mod_self _
  · simp only [hi, ite_false]
    calc
      (i + 1).val = i.val + (1 : Fin (n + 1)).val :=
        Fin.val_add_eq_of_add_lt (a := i) (b := 1) (by omega)
      _ = i.val + 1 := by rw [h1]

private theorem isDiagonal_clockVertex {n : ℕ} (hn : 2 ≤ n) {j k : ℕ}
    (hj : j < n + 1) (hk : k < n + 1) (hp : IsDiagonalPair (n + 1) (j, k)) :
    IsDiagonal s(clockVertex (n := n) j, clockVertex (n := n) k) := by
  rcases hp with ⟨hjk, hkm, hwrap⟩
  constructor
  · intro h
    have heq : clockVertex (n := n) j = clockVertex k := Sym2.mk_isDiag_iff.mp h
    have hv := congrArg Fin.val heq
    simp only [clockVertex_of_lt hj, clockVertex_of_lt hk] at hv
    omega
  · rintro ⟨i, hi⟩
    rw [boundarySide, Sym2.eq_iff] at hi
    rcases hi with ⟨hji, hki⟩ | ⟨hji, hki⟩
    all_goals
      have hvj := congrArg Fin.val hji
      have hvk := congrArg Fin.val hki
      simp only [clockVertex_of_lt hj, clockVertex_of_lt hk] at hvj hvk
      simp only [val_add_one_eq hn i] at hvj hvk
      by_cases hi : i.val = n <;> simp [hi] at hvj hvk <;> omega

private theorem isDiagonal_neg_clockVertex {n : ℕ} (hn : 2 ≤ n) {j k : ℕ}
    (hj : j < n + 1) (hk : k < n + 1) (hp : IsDiagonalPair (n + 1) (j, k)) :
    IsDiagonal s(-clockVertex (n := n) j, -clockVertex (n := n) k) := by
  have h := isDiagonal_map_neg (isDiagonal_clockVertex hn hj hk hp)
  simpa only [Sym2.map_mk] using h

private theorem ne_left_of_isDiagonal {n : ℕ} {a b : Fin (n + 1)}
    (h : IsDiagonal s(a, b)) : a ≠ b := by
  intro hab
  exact h.1 (Sym2.mk_isDiag_iff.mpr hab)

private theorem clockVertex_add_one_of_lt {n : ℕ} (hn : 2 ≤ n) {j : ℕ}
    (hj : j + 1 < n + 1) :
    clockVertex (n := n) (j + 1) = clockVertex j + 1 := by
  apply Fin.ext
  simp [clockVertex_of_lt hj, clockVertex_of_lt (by omega : j < n + 1),
    val_add_one_eq hn, ite_eq_right (by omega : j ≠ n)]

private theorem clockVertex_zero {n : ℕ} : clockVertex (n := n) 0 = 0 := by
  apply Fin.ext
  simp [clockVertex]

private theorem clockVertex_last {n : ℕ} (_hn : 2 ≤ n) :
    clockVertex (n := n) n = Fin.last n := by
  apply Fin.ext
  simp [clockVertex, Fin.last, Nat.mod_eq_of_lt (by omega : n < n + 1)]

private theorem last_add_one {n : ℕ} (hn : 2 ≤ n) : Fin.last n + 1 = (0 : Fin (n + 1)) := by
  apply Fin.ext
  simp [val_add_one_eq hn, Fin.last]

private theorem polygonVertex_self {n : ℕ} :
    polygonVertex (n + 1) (n + 1) = polygonVertex (n + 1) 0 := by
  calc
    polygonVertex (n + 1) (n + 1) =
        Complex.exp (2 * Real.pi * Complex.I + 0) := by
      simp only [polygonVertex]
      congr 1
      push_cast
      field_simp
      ring
    _ = 1 := by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_zero, mul_one]
    _ = polygonVertex (n + 1) 0 := by simp [polygonVertex]

private theorem polygonVertex_rev_add_one {n : ℕ} (hn : 2 ≤ n) (a : Fin (n + 1)) :
    polygonVertex (n + 1) ((-a).val + 1) = (boundaryPoint (time (a - 1)) : ℂ) := by
  by_cases h : (-a).val + 1 < n + 1
  · rw [polygonVertex_clockVertex h]
    congr 2
    rw [clockVertex_add_one_of_lt hn h, clockVertex_val]
    abel_nf
  · have hself : (-a).val + 1 = n + 1 := by omega
    rw [hself, polygonVertex_self]
    have ha : a = 1 := by
      apply neg_injective
      apply Fin.ext
      simp only [Fin.coe_neg_one]
      omega
    rw [ha]
    simp only [sub_self]
    simpa using (polygonVertex_neg (n := n) (0 : Fin (n + 1)))

private theorem segment_congr_of_sym2_eq {n : ℕ} {a b c d : Fin (n + 1)}
    (h : s(a, b) = s(c, d)) :
    segment ℝ (boundaryPoint (time a) : ℂ) (boundaryPoint (time b) : ℂ) =
      segment ℝ (boundaryPoint (time c) : ℂ) (boundaryPoint (time d) : ℂ) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm (𝕜 := ℝ) _ _

private theorem paperSide_segment {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k < n + 1) :
    segment ℝ (polygonVertex (n + 1) k) (polygonVertex (n + 1) (k + 1)) =
      segment ℝ (boundaryPoint (time (-clockVertex (n := n) k - 1)) : ℂ)
        (boundaryPoint (time (-clockVertex (n := n) k)) : ℂ) := by
  have h := polygonVertex_rev_add_one hn (-clockVertex (n := n) k)
  rw [neg_neg, clockVertex_of_lt hk] at h
  rw [polygonVertex_clockVertex hk, h, segment_symm]

private theorem paperSide_of_librarySide {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    segment ℝ (polygonVertex (n + 1) (-(i + 1)).val)
        (polygonVertex (n + 1) ((-(i + 1)).val + 1)) =
      segment ℝ (boundaryPoint (time i) : ℂ) (boundaryPoint (time (i + 1)) : ℂ) := by
  rw [polygonVertex_neg (i + 1), polygonVertex_rev_add_one hn (i + 1)]
  simp only [add_sub_cancel_right]
  exact segment_symm (𝕜 := ℝ) _ _

private theorem isDiagonalPair_of_lt {n : ℕ} (hn : 2 ≤ n) {j k : ℕ}
    (hj : j < n + 1) (hk : k < n + 1) (hjk : j < k)
    (hd : IsDiagonal s(clockVertex (n := n) j, clockVertex (n := n) k)) :
    IsDiagonalPair (n + 1) (j, k) := by
  have hdiff : j + 1 < k := by
    by_contra! hnot
    have heq : k = j + 1 := by omega
    subst k
    apply hd.2
    refine ⟨clockVertex (n := n) j, ?_⟩
    rw [boundarySide, ← clockVertex_add_one_of_lt hn hk]
  refine ⟨hdiff, hk, ?_⟩
  rintro ⟨rfl, hk'⟩
  have hkn : k = n := by omega
  subst k
  apply hd.2
  refine ⟨Fin.last n, ?_⟩
  rw [clockVertex_zero, clockVertex_last hn, boundarySide, last_add_one hn]
  exact Sym2.eq_swap

private theorem isDiagonalPair_or_swap {n : ℕ} (hn : 2 ≤ n) {j k : ℕ}
    (hj : j < n + 1) (hk : k < n + 1)
    (hd : IsDiagonal s(clockVertex (n := n) j, clockVertex (n := n) k)) :
    IsDiagonalPair (n + 1) (j, k) ∨ IsDiagonalPair (n + 1) (k, j) := by
  have hne : j ≠ k := by
    intro heq
    subst k
    exact hd.1 (Sym2.mk_isDiag_iff.mpr rfl)
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact Or.inl (isDiagonalPair_of_lt hn hj hk hjk hd)
  · apply Or.inr
    apply isDiagonalPair_of_lt hn hk hj hkj
    simpa only [Sym2.eq_swap] using hd

private theorem not_cross_of_left_eq {n : ℕ} {a b : Fin (n + 1)}
    (hab : a = b) (c d : Fin (n + 1)) : ¬ Cross s(a, b) s(c, d) := by
  subst b
  rw [cross_iff_strictlyAlternating]
  rintro ⟨x, y, z, w, h, he | he⟩
  · obtain ⟨hxy, hyz, hzw⟩ := h
    have heq := Sym2.eq_iff.mp he.1
    rcases heq with ⟨hx, hz⟩ | ⟨hz, hx⟩ <;> omega
  · obtain ⟨hxy, hyz, hzw⟩ := h
    have heq := Sym2.eq_iff.mp he.1
    rcases heq with ⟨hy, hw⟩ | ⟨hw, hy⟩ <;> omega

/-- Crossing is failure of noncrossing in either endpoint order. -/
private theorem cross_iff_not_nonCrossingPair_general {n : ℕ}
    {a b c d : Fin (n + 1)} (hab : a ≠ b) (hcd : c ≠ d) :
    Cross s(a, b) s(c, d) ↔
      ¬ NonCrossingPair (time a, time b) (time c, time d) := by
  rcases lt_or_gt_of_ne hab with hab | hba <;>
    rcases lt_or_gt_of_ne hcd with hcd | hdc
  · exact cross_iff_not_nonCrossingPair hab hcd
  · have he : s(c, d) = s(d, c) := Sym2.eq_swap
    rw [he]
    rw [cross_iff_not_nonCrossingPair hab hdc]
    exact not_congr ⟨fun h => nonCrossingPair_swap_right h,
      fun h => nonCrossingPair_swap_right h⟩
  · have he : s(a, b) = s(b, a) := Sym2.eq_swap
    rw [he]
    rw [cross_iff_not_nonCrossingPair hba hcd]
    exact not_congr ⟨fun h => nonCrossingPair_swap_left h,
      fun h => nonCrossingPair_swap_left h⟩
  · have hab' : s(a, b) = s(b, a) := Sym2.eq_swap
    have hcd' : s(c, d) = s(d, c) := Sym2.eq_swap
    rw [hab', hcd']
    rw [cross_iff_not_nonCrossingPair hba hdc]
    exact not_congr ⟨fun h => nonCrossingPair_swap_left (nonCrossingPair_swap_right h),
      fun h => nonCrossingPair_swap_right (nonCrossingPair_swap_left h)⟩

/-- Noncrossing has the frozen segment-intersection form in either endpoint order. -/
private theorem nonCrossingPair_iff_segment_inter_general {n : ℕ}
    {a b c d : Fin (n + 1)} (hab : a ≠ b) (hcd : c ≠ d) (hef : s(a, b) ≠ s(c, d)) :
    NonCrossingPair (time a, time b) (time c, time d) ↔
      segment ℝ (boundaryPoint (time a) : ℂ) (boundaryPoint (time b) : ℂ) ∩
          segment ℝ (boundaryPoint (time c) : ℂ) (boundaryPoint (time d) : ℂ) ⊆
        ({(boundaryPoint (time a) : ℂ), (boundaryPoint (time b) : ℂ)} : Set ℂ) ∩
          {(boundaryPoint (time c) : ℂ), (boundaryPoint (time d) : ℂ)} := by
  rcases lt_or_gt_of_ne hab with hab | hba <;>
    rcases lt_or_gt_of_ne hcd with hcd | hdc
  · exact nonCrossingPair_iff_segment_inter hab hcd hef
  · have hef' : s(a, b) ≠ s(d, c) := by
      intro h
      exact hef (h.trans Sym2.eq_swap)
    have h := nonCrossingPair_iff_segment_inter hab hdc hef'
    rw [show NonCrossingPair (time a, time b) (time c, time d) ↔
        NonCrossingPair (time a, time b) (time d, time c) from
      ⟨fun x => nonCrossingPair_swap_right x, fun x => nonCrossingPair_swap_right x⟩]
    rw [h]
    simp only [segment_symm, Set.pair_comm]
  · have hef' : s(b, a) ≠ s(c, d) := by
      intro h
      exact hef (Sym2.eq_swap.trans h)
    have h := nonCrossingPair_iff_segment_inter hba hcd hef'
    rw [show NonCrossingPair (time a, time b) (time c, time d) ↔
        NonCrossingPair (time b, time a) (time c, time d) from
      ⟨fun x => nonCrossingPair_swap_left x, fun x => nonCrossingPair_swap_left x⟩]
    rw [h]
    simp only [segment_symm, Set.pair_comm]
  · have hef' : s(b, a) ≠ s(d, c) := by
      intro h
      apply hef
      calc
        s(a, b) = s(b, a) := Sym2.eq_swap
        _ = s(d, c) := h
        _ = s(c, d) := Sym2.eq_swap
    have h := nonCrossingPair_iff_segment_inter hba hdc hef'
    rw [show NonCrossingPair (time a, time b) (time c, time d) ↔
        NonCrossingPair (time b, time a) (time d, time c) from
      ⟨fun x => nonCrossingPair_swap_right (nonCrossingPair_swap_left x),
        fun x => nonCrossingPair_swap_left (nonCrossingPair_swap_right x)⟩]
    rw [h]
    simp only [segment_symm, Set.pair_comm]

private theorem coe_polygonDissectionCompact {n : ℕ} (D : PolygonDissection n) :
    (polygonDissectionCompact D : Set ClosedDisk) = codedSet (polygonDissectionRelation D) := by
  change closure (codedSet (polygonDissectionRelation D)) = codedSet (polygonDissectionRelation D)
  apply IsClosed.closure_eq
  apply IsCompact.isClosed
  apply IsCompact.union (isCompact_chord 0 0)
  have hfin : (polygonDissectionRelation D).Finite := by
    apply (Set.finite_range (fun q : Fin (n + 1) × Fin (n + 1) =>
      (polygonVertexTime q.1, polygonVertexTime q.2))).subset
    rintro p ⟨i, j, _, rfl⟩
    exact ⟨(i, j), rfl⟩
  exact hfin.isCompact_biUnion fun p _ => isCompact_chord p.1 p.2

/-- The compact coding of a dissection is exactly its finite union of geometric edges. -/
private theorem toPlane_polygonDissectionCompact {n : ℕ} (D : PolygonDissection n) :
    toPlane (polygonDissectionCompact D) =
      {z | ∃ i j : Fin (n + 1), IsEdge D s(i, j) ∧
        z ∈ segment ℝ (boundaryPoint (time i) : ℂ) (boundaryPoint (time j) : ℂ)} := by
  rw [toPlane, coe_polygonDissectionCompact]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with hw | hw
    · have hz : (w : ℂ) = boundaryPoint (time (n := n) 0) := by
        rw [time_zero]
        simpa only [chord, segment_same, Set.mem_ofPred_eq, Set.mem_singleton_iff] using hw
      refine ⟨0, 1, Or.inl ⟨0, by simp [boundarySide]⟩, ?_⟩
      rw [hz]
      exact left_mem_segment ℝ _ _
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hw
      obtain ⟨hp, hwp⟩ := Set.mem_iUnion.mp hp
      obtain ⟨i, j, hij, rfl⟩ := hp
      exact ⟨i, j, hij, hwp⟩
  · rintro ⟨i, j, hij, hz⟩
    have hzdisk : z ∈ ClosedDisk := (convex_closedBall (0 : ℂ) 1).segment_subset
      (boundaryPoint (time i)).property (boundaryPoint (time j)).property hz
    let w : ClosedDisk := ⟨z, hzdisk⟩
    refine ⟨w, ?_, rfl⟩
    apply Or.inr
    apply Set.mem_iUnion.mpr
    refine ⟨(time i, time j), Set.mem_iUnion.mpr ⟨⟨i, j, hij, rfl⟩, hz⟩⟩

private theorem isPolygonDissection_toPlane {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    IsPolygonDissection (n + 1) (toPlane (polygonDissectionCompact D)) := by
  classical
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p =>
      IsDiagonalPair (n + 1) p ∧
        s(-clockVertex (n := n) p.1, -clockVertex (n := n) p.2) ∈ D.diagonals
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp q hq hpq
    have hpdata := Finset.mem_filter.mp hp
    have hqdata := Finset.mem_filter.mp hq
    have hpbox := Finset.mem_product.mp hpdata.1
    have hqbox := Finset.mem_product.mp hqdata.1
    have hp1 := Finset.mem_range.mp hpbox.1
    have hp2 := Finset.mem_range.mp hpbox.2
    have hq1 := Finset.mem_range.mp hqbox.1
    have hq2 := Finset.mem_range.mp hqbox.2
    have hdp := D.isDiagonal _ hpdata.2.2
    have hdq := D.isDiagonal _ hqdata.2.2
    have hpne := ne_left_of_isDiagonal hdp
    have hqne := ne_left_of_isDiagonal hdq
    have hef : s(-clockVertex (n := n) p.1, -clockVertex p.2) ≠
        s(-clockVertex (n := n) q.1, -clockVertex q.2) := by
      intro he
      apply hpq
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · apply Prod.ext
        · apply clockVertex_injective_on_lt hp1 hq1
          exact neg_injective h1
        · apply clockVertex_injective_on_lt hp2 hq2
          exact neg_injective h2
      · have h1' := clockVertex_injective_on_lt hp1 hq2 (neg_injective h1)
        have h2' := clockVertex_injective_on_lt hp2 hq1 (neg_injective h2)
        have hp' := hpdata.2.1.1
        have hq' := hqdata.2.1.1
        omega
    have hnp : NonCrossingPair
        (time (-clockVertex (n := n) p.1), time (-clockVertex (n := n) p.2))
        (time (-clockVertex (n := n) q.1), time (-clockVertex (n := n) q.2)) := by
      by_contra hn
      exact D.noncrossing _ hpdata.2.2 _ hqdata.2.2
        ((cross_iff_not_nonCrossingPair_general hpne hqne).mpr hn)
    have hs := (nonCrossingPair_iff_segment_inter_general hpne hqne hef).mp hnp
    simpa only [polygonVertex_clockVertex hp1, polygonVertex_clockVertex hp2,
      polygonVertex_clockVertex hq1, polygonVertex_clockVertex hq2] using hs
  · rw [toPlane_polygonDissectionCompact]
    ext z
    constructor
    · rintro ⟨a, b, hab, hz⟩
      rcases hab with hb | hd
      · obtain ⟨i, hi⟩ := hb
        rw [segment_congr_of_sym2_eq hi] at hz
        apply Or.inl
        apply Set.mem_iUnion.mpr
        refine ⟨(-(i + 1)).val, Set.mem_iUnion.mpr
          ⟨Finset.mem_range.mpr (-(i + 1)).isLt, ?_⟩⟩
        rwa [paperSide_of_librarySide hn]
      · apply Or.inr
        have hdneg : IsDiagonal s(-a, -b) := by
          simpa only [Sym2.map_mk] using isDiagonal_map_neg (D.isDiagonal _ hd)
        have hpair : IsDiagonalPair (n + 1) ((-a).val, (-b).val) ∨
            IsDiagonalPair (n + 1) ((-b).val, (-a).val) := by
          apply isDiagonalPair_or_swap hn (-a).isLt (-b).isLt
          simpa only [clockVertex_val] using hdneg
        rcases hpair with hpair | hpair
        · have hpS : ((-a).val, (-b).val) ∈ S := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (-a).isLt,
              Finset.mem_range.mpr (-b).isLt⟩, hpair, ?_⟩
            simpa only [clockVertex_val, neg_neg] using hd
          apply Set.mem_iUnion.mpr
          refine ⟨((-a).val, (-b).val), Set.mem_iUnion.mpr ⟨hpS, ?_⟩⟩
          simpa only [polygonVertex_neg] using hz
        · have hpS : ((-b).val, (-a).val) ∈ S := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (-b).isLt,
              Finset.mem_range.mpr (-a).isLt⟩, hpair, ?_⟩
            simpa only [clockVertex_val, neg_neg, Sym2.eq_swap] using hd
          apply Set.mem_iUnion.mpr
          refine ⟨((-b).val, (-a).val), Set.mem_iUnion.mpr ⟨hpS, ?_⟩⟩
          rw [polygonVertex_neg b, polygonVertex_neg a, segment_symm]
          exact hz
    · rintro (hz | hz)
      · apply Set.mem_iUnion.mp at hz
        obtain ⟨k, hz⟩ := hz
        apply Set.mem_iUnion.mp at hz
        obtain ⟨hk, hz⟩ := hz
        have hklt := Finset.mem_range.mp hk
        rw [paperSide_segment hn hklt] at hz
        have hi : (-clockVertex (n := n) k - 1) + 1 = -clockVertex k := by abel_nf
        refine ⟨-clockVertex (n := n) k - 1, -clockVertex k,
          Or.inl ⟨-clockVertex k - 1, ?_⟩, hz⟩
        simp only [boundarySide, hi]
      · apply Set.mem_iUnion.mp at hz
        obtain ⟨p, hz⟩ := hz
        apply Set.mem_iUnion.mp at hz
        obtain ⟨hp, hz⟩ := hz
        have hpdata := Finset.mem_filter.mp hp
        have hpbox := Finset.mem_product.mp hpdata.1
        have hp1 := Finset.mem_range.mp hpbox.1
        have hp2 := Finset.mem_range.mp hpbox.2
        refine ⟨-clockVertex (n := n) p.1, -clockVertex p.2, Or.inr hpdata.2.2, ?_⟩
        simpa only [polygonVertex_clockVertex hp1, polygonVertex_clockVertex hp2] using hz

private theorem exists_dissection_of_isPolygonDissection {n : ℕ} (hn : 2 ≤ n)
    {K : Set ℂ} (hK : IsPolygonDissection (n + 1) K) :
    ∃ D : PolygonDissection n, toPlane (polygonDissectionCompact D) = K := by
  classical
  obtain ⟨S, hdiag, hnoncross, hK⟩ := hK
  let E : ℕ × ℕ → Sym2 (Fin (n + 1)) := fun p =>
    s(-clockVertex (n := n) p.1, -clockVertex (n := n) p.2)
  have hp1 {p : ℕ × ℕ} (hp : IsDiagonalPair (n + 1) p) : p.1 < n + 1 := by
    have h₁ := hp.1
    have h₂ := hp.2.1
    omega
  have hp2 {p : ℕ × ℕ} (hp : IsDiagonalPair (n + 1) p) : p.2 < n + 1 := hp.2.1
  let D : PolygonDissection n :=
    { diagonals := S.image E
      isDiagonal := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        exact isDiagonal_neg_clockVertex hn (hp1 (hdiag p hp)) (hp2 (hdiag p hp)) (hdiag p hp)
      noncrossing := by
        intro e he f hf hcross
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
        by_cases hpq : p = q
        · subst q
          exact cross_irrefl _ hcross
        · have hdp := isDiagonal_neg_clockVertex hn (hp1 (hdiag p hp))
            (hp2 (hdiag p hp)) (hdiag p hp)
          have hdq := isDiagonal_neg_clockVertex hn (hp1 (hdiag q hq))
            (hp2 (hdiag q hq)) (hdiag q hq)
          have hpne := ne_left_of_isDiagonal hdp
          have hqne := ne_left_of_isDiagonal hdq
          have hef : E p ≠ E q := by
            intro heq
            rw [heq] at hcross
            exact cross_irrefl _ hcross
          have hs := hnoncross p hp q hq hpq
          have hs' :
              segment ℝ (boundaryPoint (time (-clockVertex (n := n) p.1)) : ℂ)
                  (boundaryPoint (time (-clockVertex (n := n) p.2)) : ℂ) ∩
                segment ℝ (boundaryPoint (time (-clockVertex (n := n) q.1)) : ℂ)
                  (boundaryPoint (time (-clockVertex (n := n) q.2)) : ℂ) ⊆
              ({(boundaryPoint (time (-clockVertex (n := n) p.1)) : ℂ),
                (boundaryPoint (time (-clockVertex (n := n) p.2)) : ℂ)} : Set ℂ) ∩
                {(boundaryPoint (time (-clockVertex (n := n) q.1)) : ℂ),
                  (boundaryPoint (time (-clockVertex (n := n) q.2)) : ℂ)} := by
            simpa only [polygonVertex_clockVertex (hp1 (hdiag p hp)),
              polygonVertex_clockVertex (hp2 (hdiag p hp)),
              polygonVertex_clockVertex (hp1 (hdiag q hq)),
              polygonVertex_clockVertex (hp2 (hdiag q hq))] using hs
          have hnp := (nonCrossingPair_iff_segment_inter_general hpne hqne hef).mpr hs'
          exact (cross_iff_not_nonCrossingPair_general hpne hqne).mp hcross hnp }
  refine ⟨D, ?_⟩
  rw [hK, toPlane_polygonDissectionCompact]
  ext z
  constructor
  · rintro ⟨a, b, hab, hz⟩
    rcases hab with hb | hd
    · obtain ⟨i, hi⟩ := hb
      rw [segment_congr_of_sym2_eq hi] at hz
      apply Or.inl
      apply Set.mem_iUnion.mpr
      refine ⟨(-(i + 1)).val, Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (-(i + 1)).isLt, ?_⟩⟩
      rwa [paperSide_of_librarySide hn]
    · apply Or.inr
      change s(a, b) ∈ S.image E at hd
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hd
      rw [segment_congr_of_sym2_eq he.symm] at hz
      apply Set.mem_iUnion.mpr
      refine ⟨p, Set.mem_iUnion.mpr ⟨hp, ?_⟩⟩
      change z ∈ segment ℝ (boundaryPoint (time (-clockVertex (n := n) p.1)) : ℂ)
        (boundaryPoint (time (-clockVertex (n := n) p.2)) : ℂ) at hz
      simpa only [polygonVertex_clockVertex (hp1 (hdiag p hp)),
        polygonVertex_clockVertex (hp2 (hdiag p hp))] using hz
  · rintro (hz | hz)
    · apply Set.mem_iUnion.mp at hz
      obtain ⟨k, hz⟩ := hz
      apply Set.mem_iUnion.mp at hz
      obtain ⟨hk, hz⟩ := hz
      have hklt := Finset.mem_range.mp hk
      rw [paperSide_segment hn hklt] at hz
      have hi : (-clockVertex (n := n) k - 1) + 1 = -clockVertex k := by abel_nf
      refine ⟨-clockVertex (n := n) k - 1, -clockVertex k,
        Or.inl ⟨-clockVertex k - 1, ?_⟩, hz⟩
      simp only [boundarySide, hi]
    · apply Set.mem_iUnion.mp at hz
      obtain ⟨p, hz⟩ := hz
      apply Set.mem_iUnion.mp at hz
      obtain ⟨hp, hz⟩ := hz
      refine ⟨-clockVertex (n := n) p.1, -clockVertex p.2, Or.inr ?_, ?_⟩
      · change E p ∈ S.image E
        exact Finset.mem_image_of_mem E hp
      · simpa only [polygonVertex_clockVertex (hp1 (hdiag p hp)),
          polygonVertex_clockVertex (hp2 (hdiag p hp))] using hz

/-- **Definition 1.1** (dissections). The geometric realisation of the combinatorial dissections
`PolygonDissection n` is a bijection onto the dissections of the polygon `P_{n+1}`. -/
theorem main {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun Dn : PolygonDissection n => toPlane (polygonDissectionCompact Dn)) ∧
      Set.range (fun Dn : PolygonDissection n => toPlane (polygonDissectionCompact Dn)) =
        {K | IsPolygonDissection (n + 1) K} := by
  constructor
  · intro D E h
    apply polygonDissectionCompact_injective hn
    apply SetLike.coe_injective
    exact Subtype.val_injective.image_injective h
  · ext K
    constructor
    · rintro ⟨D, rfl⟩
      exact isPolygonDissection_toPlane hn D
    · intro hK
      obtain ⟨D, hD⟩ := exists_dissection_of_isPolygonDissection hn hK
      exact ⟨D, hD⟩

theorem toPlane_realization {n : ℕ} (D : PolygonDissection n) :
    toPlane (polygonDissectionCompact D) =
      {z | ∃ i j : Fin (n + 1), IsEdge D s(i, j) ∧
        z ∈ segment ℝ (boundaryPoint (polygonVertexTime i) : ℂ)
          (boundaryPoint (polygonVertexTime j) : ℂ)} := by
  exact toPlane_polygonDissectionCompact D

theorem polygonVertex_clockVertex_eq {n : ℕ} {k : ℕ} (hk : k < n + 1) :
    polygonVertex (n + 1) k =
      (boundaryPoint (polygonVertexTime (-clockVertex (n := n) k)) : ℂ) := by
  exact polygonVertex_clockVertex hk

theorem polygonVertex_neg_eq {n : ℕ} (a : Fin (n + 1)) :
    polygonVertex (n + 1) (-a).val = (boundaryPoint (polygonVertexTime a) : ℂ) := by
  exact polygonVertex_neg a

end StableLaminations.Proofs.Numbered.Definition1_1Dissection
