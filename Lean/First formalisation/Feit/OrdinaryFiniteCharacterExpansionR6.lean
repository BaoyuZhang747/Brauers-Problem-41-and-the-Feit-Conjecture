import Feit.VirtualDeterminant
import Feit.TensorCharacterNormalization

/-! Recover the coefficients of a literal finite expansion in distinct
actual irreducible characters. The expansion identity is explicit here;
concrete canonical polynomial and Harish-Chandra joins supply it separately. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.OrdinaryFiniteCharacterExpansionR6
variable {G I : Type} [Group G] [Finite G] [Fintype I]

theorem irreducible_pairing (chi psi : Irr G) :
    characterInnerProduct (chi : G → ℂ) (psi : G → ℂ) =
      if psi = chi then (1 : ℂ) else 0 := by
  classical
  have he := VirtualCharacter.coefficient_eq_pairing (Finsupp.single psi 1) chi
  simpa only [VirtualCharacter.character_single, Int.cast_one, one_mul,
    Finsupp.single_apply, Int.cast_ite, Int.cast_zero] using he

theorem pairing_sum (rho : I → Irr G) (hinj : Function.Injective rho)
    (c : I → ℂ) (j : I) :
    characterInnerProduct (rho j : G → ℂ) (fun g => ∑ i, c i * rho i g) = c j := by
  classical
  have hs : characterInnerProduct (rho j : G → ℂ) (fun g => ∑ i, c i * rho i g) =
      ∑ i, characterInnerProduct (rho j : G → ℂ) (fun g => c i * rho i g) := by
    unfold characterInnerProduct
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hs]
  simp only [characterInnerProduct_const_mul_right, irreducible_pairing, hinj.eq_iff]
  simp

theorem pairing_of_expansion (rho : I → Irr G) (hinj : Function.Injective rho)
    (c : I → ℂ) (f : G → ℂ) (hexpansion : f = fun g => ∑ i, c i * rho i g)
    (j : I) : characterInnerProduct (rho j : G → ℂ) f = c j := by
  rw [hexpansion]
  exact pairing_sum rho hinj c j

end Feit.OrdinaryFiniteCharacterExpansionR6
