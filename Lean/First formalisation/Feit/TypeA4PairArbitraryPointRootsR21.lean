import Feit.TypeA4PairArbitraryPointFrobeniusR21

/-! The SAME arbitrary order-five torus point has the exact original root-pair
kernel. No primitive-root point replaces it, and no finite E8 identification
is assumed. The prime residue quotient forces equality from nontriviality. -/
noncomputable section
namespace Feit.TypeA4PairArbitraryPointRootsR21
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairKernelRootsR20 TypeADiagonalLatticesR8

variable {K : Type*} [Field K] (t : glued →+ Additive Kˣ)
  (hroot : rootPair.comap glued.subtype ≤ t.ker)

include hroot

theorem kernel_eq_of_ne_zero (ht : t ≠ 0) : t.ker = rootResidue.ker := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hker : rootResidue.ker ≤ t.ker := by
    rw [rootResidue_kernel]
    exact hroot
  apply le_antisymm
  · intro x hx
    change t x = 0 at hx
    change rootResidue x = 0
    by_contra hr
    apply ht
    apply AddMonoidHom.ext
    intro y
    change t y = 0
    let a : ZMod 5 := rootResidue y / rootResidue x
    let n : ℕ := a.val
    have hs : (n : ZMod 5) * rootResidue x = rootResidue y := by
      dsimp [n, a]
      rw [ZMod.natCast_zmod_val]
      exact div_mul_cancel₀ _ hr
    have hz : rootResidue (y - n • x) = 0 := by
      rw [map_sub, map_nsmul, nsmul_eq_mul, hs, sub_self]
    have hy : t (y - n • x) = 0 := hker hz
    simpa only [map_sub, map_nsmul, hx, smul_zero, sub_zero] using hy
  · exact hker

theorem kernel_eq (horder : addOrderOf t = 5) : t.ker = rootResidue.ker := by
  apply kernel_eq_of_ne_zero t hroot
  intro hz
  rw [hz, addOrderOf_zero] at horder
  norm_num at horder

theorem eq_zero_iff (horder : addOrderOf t = 5) (x : glued) :
    t x = 0 ↔ rootResidue x = 0 := by
  change x ∈ t.ker ↔ x ∈ rootResidue.ker
  rw [kernel_eq t hroot horder]

/-- Exact annihilated norm-two roots, for the supplied point itself. -/
theorem annihilated_roots (horder : addOrderOf t = 5) (x : glued) :
    ((t x).toMul = 1 ∧ pairForm x.val x.val = 2) ↔
      (∃ i j : Fin 5, i ≠ j ∧ x.val = (root (Fin 5) i j, 0)) ∨
        (∃ i j : Fin 5, i ≠ j ∧ x.val = (0, root (Fin 5) i j)) := by
  change (t x = 0 ∧ pairForm x.val x.val = 2) ↔ _
  rw [eq_zero_iff t hroot horder]
  exact kernel_norm_two_iff x

end Feit.TypeA4PairArbitraryPointRootsR21
