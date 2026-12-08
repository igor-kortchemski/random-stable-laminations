module

public import StableLaminations.Defs
import StableLaminations.Proofs.ChordLemma
import BGW.Laminations.ConditionedDissectionBrownianAux

/-!
# Proof of the identification of the coded endpoint sets at `θ = 2`

The statement itself is frozen in `StableLaminations.Statements`
(`StableLaminations.brownian_codedEndpoints_ae`), whose proof refers to `main` below.

Almost surely, `levyExcLaw 2` is carried by continuous excursions with distinct interior local
minima (`exists_brownian_path_section`). On such a path, a first-return pair is a minimum pair of
Definition 2.4, and a minimum pair which is not a first-return pair has a unique interior minimum
time, which splits it into two first-return pairs; so it adds no endpoint
(`ChordLemma.codedEndpoints_cadlag_eq_minimality`).
-/

public section

open MeasureTheory Filter Topology TopologicalSpace
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open scoped ENNReal

namespace StableLaminations.Proofs.BrownianEndpoints

/-- At `θ = 2` the endpoint sets coded by first returns and by the minimum relation agree almost
surely. -/
theorem main :
    ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      codedEndpoints (cadlagChordRelation Z) = codedEndpoints (minimalityChordRelation Z) := by
  obtain ⟨g, -, -, hg⟩ := BGW.Laminations.ConditionedDissection.exists_brownian_path_section
  filter_upwards [hg, levyExcLaw_endpoints_pos (θ := 2) (by norm_num)] with Z hZ hEnd
  obtain ⟨hZf, hreg, -, -⟩ := hZ
  let f : C(unitInterval, ℝ) := Real.sqrt 2 • g Z
  have hf (t : unitInterval) : Z t = f t := congrArg (fun X : D 1 ℝ => X t) hZf
  have hf0 : f 0 = 0 := (hf 0).symm.trans hEnd.1
  have hf1 : f 1 = 0 := (hf 1).symm.trans hEnd.2.2.1
  have hpos (t : unitInterval) (ht : 0 < t) (ht1 : t < 1) : 0 < f t := by
    rw [← hf]
    exact hEnd.2.1 t ht ht1
  exact ChordLemma.codedEndpoints_cadlag_eq_minimality hf hf0 hf1 hpos hreg.1

end StableLaminations.Proofs.BrownianEndpoints
