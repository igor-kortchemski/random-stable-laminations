module

public import StableLaminations.DefsAux
public import BGW.Tree.AttachedForestHeight
public import BGW.LocallyFinite.SizeConditioning

/-!
# Proof of `StableLaminations.definition_1_2`

A finite Ulam–Harris tree is the set of present addresses of a finite canonical
offspring field.  This identifies the library's plane trees with Definition 1.2.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Definition1_2

open StableLaminations

private theorem present_append_singleton (T : LocallyFinite.Tree) (u : List ℕ) (j : ℕ) :
    LocallyFinite.Present T (u ++ [j]) ↔
      LocallyFinite.Present T u ∧ 1 ≤ j ∧ j ≤ T.val u := by
  induction u generalizing T with
  | nil => simp [LocallyFinite.Present, LocallyFinite.degree]
  | cons i u ih =>
      simp only [List.cons_append, LocallyFinite.present_cons]
      rw [ih]
      aesop

private theorem tree_eq_of_present_eq {T S : LocallyFinite.Tree}
    (h : {u | LocallyFinite.Present T u} = {u | LocallyFinite.Present S u}) : T = S := by
  apply Subtype.ext
  funext u
  have hmem (v : List ℕ) : LocallyFinite.Present T v ↔ LocallyFinite.Present S v := by
    change v ∈ {u | LocallyFinite.Present T u} ↔ v ∈ {u | LocallyFinite.Present S u}
    rw [h]
  by_cases hu : LocallyFinite.Present T u
  · have huS : LocallyFinite.Present S u := (hmem u).mp hu
    apply Nat.le_antisymm
    · by_cases hz : T.val u = 0
      · omega
      · have hv : LocallyFinite.Present T (u ++ [T.val u]) :=
          (present_append_singleton T u (T.val u)).2 ⟨hu, by omega⟩
        have hvS := (present_append_singleton S u (T.val u)).1 ((hmem _).mp hv)
        exact hvS.2.2
    · by_cases hz : S.val u = 0
      · omega
      · have hv : LocallyFinite.Present S (u ++ [S.val u]) :=
          (present_append_singleton S u (S.val u)).2 ⟨huS, by omega⟩
        have hvT := (present_append_singleton T u (S.val u)).1 ((hmem _).mpr hv)
        exact hvT.2.2
  · have huS : ¬ LocallyFinite.Present S u := fun hs => hu ((hmem u).mpr hs)
    rw [LocallyFinite.not_present_offspring_zero T u hu,
      LocallyFinite.not_present_offspring_zero S u huS]

private theorem mem_of_mem_append_of_isUlamTree {τ : Set (List ℕ)} (hτ : IsUlamTree τ)
    {p u : List ℕ} (h : p ++ u ∈ τ) : p ∈ τ := by
  induction u generalizing p with
  | nil => simpa using h
  | cons j u ih =>
      have hchild : p ++ [j] ∈ τ := ih (p := p ++ [j]) (by
        simpa only [List.append_assoc, List.singleton_append] using h)
      exact hτ.2.2.1 p j hchild

private theorem isUlamTree_shift {τ : Set (List ℕ)} (hτ : IsUlamTree τ)
    {u : List ℕ} (hu : u ∈ τ) : IsUlamTree {v | u ++ v ∈ τ} := by
  refine ⟨?_, by simpa using hu, ?_, ?_⟩
  · apply hτ.1.preimage
    intro x _ y _ hxy
    exact List.append_cancel_left hxy
  · intro v j hv
    change u ++ (v ++ [j]) ∈ τ at hv
    exact hτ.2.2.1 (u ++ v) j (by simpa only [List.append_assoc] using hv)
  · intro v hv
    change u ++ v ∈ τ at hv
    obtain ⟨k, hk⟩ := hτ.2.2.2 (u ++ v) hv
    refine ⟨k, fun j => ?_⟩
    change u ++ (v ++ [j]) ∈ τ ↔ 1 ≤ j ∧ j ≤ k
    simpa only [List.append_assoc] using hk j

private theorem isUlamTree_ulamTree (t : PlaneTree) : IsUlamTree (ulamTree t) := by
  refine ⟨t.finiteVertices_toLocallyFinite, LocallyFinite.present_nil t.toLocallyFinite, ?_, ?_⟩
  · intro u j hu
    exact ((present_append_singleton t.toLocallyFinite u j).1 hu).1
  · intro u hu
    exact ⟨t.toLocallyFinite.val u, fun j =>
      ((present_append_singleton t.toLocallyFinite u j).trans (and_iff_right hu))⟩

private theorem exists_planeTree_of_isUlamTree {τ : Set (List ℕ)} (hτ : IsUlamTree τ) :
    ∃ t : PlaneTree, ulamTree t = τ := by
  classical
  let f : List ℕ → ℕ := fun u => if hu : u ∈ τ then Classical.choose (hτ.2.2.2 u hu) else 0
  have hf (u : List ℕ) (hu : u ∈ τ) (j : ℕ) :
      u ++ [j] ∈ τ ↔ 1 ≤ j ∧ j ≤ f u := by
    simp only [f, dite_eq_left hu]
    exact Classical.choose_spec (hτ.2.2.2 u hu) j
  have hf_zero_of_not_mem {u : List ℕ} (hu : u ∉ τ) : f u = 0 := by simp [f, hu]
  have hf_canon : LocallyFinite.Canonical f := by
    intro u j hj
    apply hf_zero_of_not_mem
    intro huj
    have hu : u ∈ τ := hτ.2.2.1 u j huj
    exact hj ((hf u hu j).mp huj)
  let shiftTree (p : List ℕ) : LocallyFinite.Tree :=
    ⟨fun v => f (p ++ v), fun v j hj => by
      simpa only [List.append_assoc] using hf_canon (p ++ v) j hj⟩
  have hpresent (p u : List ℕ) (hp : p ∈ τ) :
      LocallyFinite.Present (shiftTree p) u ↔ p ++ u ∈ τ := by
    induction u generalizing p with
    | nil => simpa using hp
    | cons j u ih =>
        rw [LocallyFinite.present_cons]
        have hdegree : LocallyFinite.degree (shiftTree p) = f p := by
          simp [LocallyFinite.degree, shiftTree]
        have hchild : LocallyFinite.child (shiftTree p) j = shiftTree (p ++ [j]) := by
          apply Subtype.ext
          funext v
          simp [LocallyFinite.child, shiftTree, List.append_assoc]
        rw [hdegree, hchild]
        have hj : p ++ [j] ∈ τ ↔ 1 ≤ j ∧ j ≤ f p := hf p hp j
        by_cases hc : p ++ [j] ∈ τ
        · rw [ih (p ++ [j]) hc]
          have hb : 1 ≤ j ∧ j ≤ f p := hj.mp hc
          simp only [List.append_assoc, List.singleton_append]
          simp [hb]
        · have hn : ¬ (1 ≤ j ∧ j ≤ f p) := fun h => hc (hj.mpr h)
          have hr : ¬ p ++ (j :: u) ∈ τ := by
            intro hmem
            apply hc
            exact mem_of_mem_append_of_isUlamTree hτ (p := p ++ [j]) (u := u) (by
              simpa only [List.append_assoc, List.singleton_append] using hmem)
          constructor
          · rintro ⟨hb1, hb2, -⟩
            exact (hn ⟨hb1, hb2⟩).elim
          · intro hmem
            exact (hr hmem).elim
  let T : LocallyFinite.Tree := shiftTree []
  have hp : {u | LocallyFinite.Present T u} = τ := by
    ext u
    simpa [T, shiftTree] using hpresent [] u (by simpa using hτ.2.1)
  have hfin : LocallyFinite.FiniteVertices T := by
    change {u | LocallyFinite.Present T u}.Finite
    rw [hp]
    exact hτ.1
  obtain ⟨t, ht⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hfin
  refine ⟨t, ?_⟩
  change {u | LocallyFinite.Present t.toLocallyFinite u} = τ
  rw [ht, hp]

private theorem degreeAt_eq_toLocallyFinite (t : PlaneTree) (u : List ℕ) :
    t.toLocallyFinite.val (PlaneTree.positiveAddress u) = PlaneTree.degreeAt t u := by
  change t.offspringAt (PlaneTree.positiveAddress u) = PlaneTree.degreeAt t u
  exact t.offspringAt_positiveAddress u

private theorem degreeCount_zero_ulamTree (t : PlaneTree) :
    t.degreeCount 0 = {u ∈ ulamTree t | t.toLocallyFinite.val u = 0}.ncard := by
  classical
  let l := t.vertices.filter (fun u => decide (PlaneTree.degreeAt t u = 0))
  have hset : {u ∈ ulamTree t | t.toLocallyFinite.val u = 0} =
      PlaneTree.positiveAddress '' (↑l.toFinset : Set (List ℕ)) := by
    ext w
    constructor
    · rintro ⟨hw, hzero⟩
      obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hw
      refine ⟨v, ?_, rfl⟩
      simp only [Finset.mem_coe, List.mem_toFinset, l, List.mem_filter,
        decide_eq_true_eq]
      refine ⟨(PlaneTree.mem_vertices_iff t v).2
        ((PlaneTree.present_toLocallyFinite t v).1 hw), ?_⟩
      rw [← degreeAt_eq_toLocallyFinite t v]
      exact hzero
    · rintro ⟨v, hv, rfl⟩
      simp only [Finset.mem_coe, List.mem_toFinset, l, List.mem_filter,
        decide_eq_true_eq] at hv
      refine ⟨(PlaneTree.present_toLocallyFinite t v).2
        ((PlaneTree.mem_vertices_iff t v).1 hv.1), ?_⟩
      rw [degreeAt_eq_toLocallyFinite t v]
      exact hv.2
  have hinj : Function.Injective PlaneTree.positiveAddress :=
    List.map_injective_iff.mpr Nat.succ_injective
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup
    ((PlaneTree.nodup_vertices t).filter _)
  rw [hcard]
  change t.degrees.count 0 = l.length
  rw [← PlaneTree.map_degreeAt_vertices t]
  simp only [l, List.count, List.countP_eq_length_filter]
  generalize t.vertices = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      by_cases h : t.degreeAt a = 0 <;> simp [h, ih]

/-- **Definition 1.2**, identifying finite plane trees with finite Ulam–Harris trees. -/
theorem main :
    Set.BijOn ulamTree Set.univ {τ | IsUlamTree τ} ∧
      ∀ t : PlaneTree,
        (∀ u ∈ ulamTree t, ∀ j : ℕ, u ++ [j] ∈ ulamTree t ↔ 1 ≤ j ∧ j ≤ t.toLocallyFinite.val u) ∧
          t.size = (ulamTree t).ncard ∧
          t.degreeCount 0 = {u ∈ ulamTree t | t.toLocallyFinite.val u = 0}.ncard ∧
          ∀ u ∈ ulamTree t, IsUlamTree {v | u ++ v ∈ ulamTree t} := by
  constructor
  · refine Set.BijOn.mk ?_ ?_ ?_
    · intro t _
      exact isUlamTree_ulamTree t
    · intro t _ s _ h
      apply PlaneTree.toLocallyFinite_injective
      exact tree_eq_of_present_eq h
    · intro τ hτ
      obtain ⟨t, rfl⟩ := exists_planeTree_of_isUlamTree hτ
      exact ⟨t, Set.mem_univ t, rfl⟩
  · intro t
    refine ⟨?_, (LocallyFinite.ncard_present_toLocallyFinite t).symm,
      degreeCount_zero_ulamTree t, ?_⟩
    · intro u hu j
      exact (present_append_singleton t.toLocallyFinite u j).trans (and_iff_right hu)
    · intro u hu
      exact isUlamTree_shift (isUlamTree_ulamTree t) hu

end StableLaminations.Proofs.Numbered.Definition1_2
