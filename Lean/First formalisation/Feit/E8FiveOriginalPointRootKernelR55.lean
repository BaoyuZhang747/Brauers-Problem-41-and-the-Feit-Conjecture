import Feit.E8A4OriginalLatticeCoordinatesR50
import Feit.TypeA4PairArbitraryPointRootsR21

/-! The SAME original torus point has exactly the original A4-pair kernel.
The R50 normalization is a proof coordinate change, not a replacement point,
positive system, or normalizer. Restricting to the GIVEN original roots gives
the literal annihilated-root set; algebraic centralizer interpretation remains
a separate precise source application. -/
noncomputable section
namespace Feit.E8FiveOriginalPointRootKernelR55
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairKernelRootsR20 E8A4OriginalLatticeCoordinatesR50

private theorem original_kernel_of_nonzero
    (L : AddSubgroup WeightPair) (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair, x ∈ L ↔
      ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
    {K : Type*} [Field K] (t : L →+ Additive Kˣ)
    (hkernel : rootPair.comap L.subtype ≤ t.ker) (ht : t ≠ 0) :
    t.ker = rootPair.comap L.subtype := by
  let N := originalNormalization L hroot hself
  let tn : glued →+ Additive Kˣ := t.comp N.equivalence.symm.toAddMonoidHom
  have hnroot : rootPair.comap glued.subtype ≤ tn.ker := by
    intro x hx
    have hx' : x ∈ (rootPair.comap L.subtype).map N.equivalence.toAddMonoidHom := by
      rw [N.roots]
      exact hx
    obtain ⟨y, hy, hxy⟩ := hx'
    change t (N.equivalence.symm x) = 0
    rw [← hxy]
    change t (N.equivalence.symm (N.equivalence y)) = 0
    rw [N.equivalence.symm_apply_apply]
    exact hkernel hy
  have htn : tn ≠ 0 := by
    intro hz
    apply ht
    apply AddMonoidHom.ext
    intro x
    change t x = 0
    have hx := DFunLike.congr_fun hz (N.equivalence x)
    change t (N.equivalence.symm (N.equivalence x)) = 0 at hx
    simpa only [N.equivalence.symm_apply_apply] using hx
  have hker := TypeA4PairArbitraryPointRootsR21.kernel_eq_of_ne_zero tn hnroot htn
  ext x
  have hvalue : tn (N.equivalence x) = t x := by
    change t (N.equivalence.symm (N.equivalence x)) = t x
    rw [N.equivalence.symm_apply_apply]
  change t x = 0 ↔ x ∈ rootPair.comap L.subtype
  rw [← hvalue]
  change N.equivalence x ∈ tn.ker ↔ x ∈ rootPair.comap L.subtype
  rw [hker, rootResidue_kernel, ← N.roots]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hsame : y = x := N.equivalence.injective hyx
    exact hsame ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

variable {G : Type*} [Group G] (T : Subgroup G) (L : AddSubgroup WeightPair)
  (hroot : rootPair ≤ L)
  (hself : ∀ x : WeightPair, x ∈ L ↔
    ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
  {K : Type*} [Field K]
  (evaluation : T ≃* Multiplicative (L →+ Additive Kˣ))
  (s : T) (horder : orderOf s = 5)
  (hrootKernel : rootPair.comap L.subtype ≤ ((evaluation s).toAdd).ker)

include hroot hself horder hrootKernel in
/-- Nontriviality of the SAME order-five point makes its original kernel exact. -/
theorem original_point_kernel :
    ((evaluation s).toAdd).ker = rootPair.comap L.subtype := by
  apply original_kernel_of_nonzero L hroot hself (evaluation s).toAdd hrootKernel
  intro hz
  have he : evaluation s = 1 := hz
  have hs : s = 1 := evaluation.injective (he.trans (map_one evaluation).symm)
  rw [hs, orderOf_one] at horder
  norm_num at horder

include hroot hself horder hrootKernel in
/-- Restriction to the GIVEN root set; no second point or coordinate-root set. -/
theorem original_annihilated_root_set (roots : Set L) :
    {x : L | x ∈ roots ∧ ((evaluation s).toAdd x).toMul = 1} =
      {x : L | x ∈ roots ∧ x.val ∈ rootPair} := by
  have hk := original_point_kernel T L hroot hself evaluation s horder hrootKernel
  ext x
  change (x ∈ roots ∧ x ∈ ((evaluation s).toAdd).ker) ↔
    (x ∈ roots ∧ x ∈ rootPair.comap L.subtype)
  rw [hk]

end Feit.E8FiveOriginalPointRootKernelR55
