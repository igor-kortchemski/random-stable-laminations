module

public import StableLaminations.DefsAux
public import BGW.LocallyFinite.CriticalSupport

/-!
# Proof of `StableLaminations.proposition_1_4_i`

The leaf-count mass formula identifies the two normalizers up to the positive leaf factor.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set
open BGW BGW.Laminations BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.Dissection
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal

namespace StableLaminations.Proofs.Numbered.Proposition1_4I

/-- **Proposition 1.4**, first part. -/
theorem main {μ : PMF ℕ} (hc : IsCritical μ) (hμ1 : μ 1 = 0) {n : ℕ} (hn : 2 ≤ n) :
    0 < dissectionNormalizer μ n ↔
      0 < LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.leafCountEvent n) := by
  change 0 < dissectionNormalizer μ n ↔
    0 < LocallyFinite.bienaymeLaw μ.toMeasure (LeafConditioning.leafCountEvent n)
  rw [BGW.Laminations.bienaymeLaw_leafCountEvent_eq hn hμ1]
  change 0 < BGW.Laminations.polygonBoltzmannNormalizer μ n ↔
    0 < μ 0 ^ n * BGW.Laminations.polygonBoltzmannNormalizer μ n
  have hμ0 : μ 0 ≠ 0 := hc.apply_zero_ne_zero (hμ1 ▸ zero_ne_one)
  constructor
  · intro hZ
    exact ENNReal.mul_pos_iff.mpr ⟨pos_iff_ne_zero.mpr (pow_ne_zero _ hμ0), hZ⟩
  · intro h
    exact (ENNReal.mul_pos_iff.mp h).2

end StableLaminations.Proofs.Numbered.Proposition1_4I
