import Feit.MarkedUnitaryRadicalCoordinatesR6
import Feit.MarkedLinearRadicalFixedSpacesR6

/-! The first isotropic space is recovered from the genuine marked unitary
radical. No nondegenerate middle block is required. -/

noncomputable section
namespace Feit.MarkedUnitaryRadicalFixedSpaceR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedThreeBlockUnipotentR6
open MarkedUnitaryRadicalCoordinatesR6 MarkedUnitaryParabolicProjectionR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

theorem radical_fixes_first (g : ambient K l v)
    (hg : g ∈ unipotentRadical F K hquad l v)
    (x : Index l v → K) (hx : x ∈ firstSpace K l v) : g.val *ᵥ x = x := by
  rw [unipotentRadical_eq_inter] at hg
  exact MarkedLinearRadicalFixedSpacesR6.radical_fixes_first K l v g hg.1 x hx

theorem fixed_last_zero (x : Index l v → K)
    (hx : ∀ g : ambient K l v, g ∈ unipotentRadical F K hquad l v → g.val *ᵥ x = x)
    (i : Fin l) : x (.inr (.inr i)) = 0 := by
  have he := congrFun (hx (centerUnit F K hquad l v)
    (centerUnit_mem_radical F K hquad l v)) (.inl i)
  change (upperMatrix K l v 0 0 _ *ᵥ x) (.inl i) = x (.inl i) at he
  erw [upperMatrix_mulVec_first] at he
  have hz : SignedHermitianStringCoefficientsR2.skewCoefficient F K hquad *
      x (.inr (.inr i)) = 0 := by
    simpa [Matrix.zero_apply, ite_mul] using he
  exact (mul_eq_zero.mp hz).resolve_left
    (SignedHermitianStringCoefficientsR2.skewCoefficient_ne_zero F K hquad)

theorem fixed_middle_zero (hl : 0 < l) (x : Index l v → K)
    (hx : ∀ g : ambient K l v, g ∈ unipotentRadical F K hquad l v → g.val *ᵥ x = x)
    (j : Fin v) : x (.inr (.inl j)) = 0 := by
  let i : Fin l := ⟨0, hl⟩
  let X : Matrix (Fin l) (Fin v) K := Matrix.single i j 1
  have he := congrFun (hx (rowUnit F K hquad l v X)
    (rowUnit_mem_radical F K hquad l v X)) (.inl i)
  change (upperMatrix K l v X _ _ *ᵥ x) (.inl i) = x (.inl i) at he
  erw [upperMatrix_mulVec_first] at he
  have hz : ∀ t : Fin l, x (.inr (.inr t)) = 0 := fixed_last_zero F K hquad l v x hx
  simp [hz, X, Matrix.single] at he
  exact he

theorem fixed_iff_first (hl : 0 < l) (x : Index l v → K) :
    (∀ g : ambient K l v, g ∈ unipotentRadical F K hquad l v → g.val *ᵥ x = x) ↔
      x ∈ firstSpace K l v := by
  constructor
  · intro hx
    apply (MarkedUnitaryFlagR6.first_mem_iff K l v x).mpr
    exact ⟨fixed_middle_zero F K hquad l v hl x hx, fixed_last_zero F K hquad l v x hx⟩
  · exact fun hx g hg => radical_fixes_first F K hquad l v g hg x hx

end Feit.MarkedUnitaryRadicalFixedSpaceR6
