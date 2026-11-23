import Feit.SemilinearCharacterTransportR22
import Feit.RationalRangeCoefficientExtensionR22

/-! The character of the constructed target extension on the SAME rational
primitive index is the coefficient image of the original extension character.
No target extension or equivalence is chosen again. -/

noncomputable section
open scoped TensorProduct
namespace Feit.RationalRangeCoefficientCharacterR22
open Representation RationalHeckeCornerR2 StandardMatrixProductCornerR2

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {G L V W A ι : Type*} [Group G] [Group L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [Ring A] [Algebra ℚ A]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (rho : Representation ℂ G V) (tau : Representation ℂ G W) (σ : ℂ ≃+* ℂ)
  (E : V ≃ₛₗ[σ.toRingHom] W) (hE : ∀ g x, E (rho g x) = tau g (E x))
  (α : ℂ ⊗[ℚ] A ≃ₐ[ℂ] IntertwiningMap rho rho) (i : ι) (j : n i)

theorem extension_character
    (R : Representation ℂ L (LinearMap.range (rationalImage n eA rho α i j).toLinearMap))
    (a : L) :
    (RationalRangeCoefficientExtensionR22.extension n eA rho tau σ E hE α i j R).character a =
      σ (R.character a) :=
  SemilinearCharacterTransportR22.character_conjugate σ
    (RationalRangeCoefficientExtensionR22.rangeEquiv n eA rho tau σ E hE α i j) R a

end Feit.RationalRangeCoefficientCharacterR22
