import Feit.B3MixedOriginalCommonPhaseR51

/-! The actual signed parabolic pairing comes from the original regular
constituent of ONE rational series. The raw inputs are the universal
Alvis--Curtis isometry, signed irreducible dual and its original signed
Gelfand--Graev formula (DM 7.2, 10.2, 12.3). The desired virtual pairing
one is derived; the whole virtual character need not restrict irreducibly. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.B3MixedOriginalACPairingR51
open B3MixedOriginalNormalInductionR51

variable {G : Type*} [Group G] [Finite G]

theorem original_ac_pairing (chi psi : Irr G)
    (D : VirtualCharacter G →+ VirtualCharacter G)
    (hiso : ∀ x y : VirtualCharacter G,
      characterInnerProduct (VirtualCharacter.character (D x)) (VirtualCharacter.character (D y)) =
        characterInnerProduct (VirtualCharacter.character x) (VirtualCharacter.character y))
    (GG : VirtualCharacter G)
    (hregular : characterInnerProduct (chi : G → ℂ) (VirtualCharacter.character GG) = 1)
    (sign : ℤ) (hdual : D (Finsupp.single chi 1) = sign • Finsupp.single psi 1)
    (f : G → ℂ) (hformula : VirtualCharacter.character (D GG) = f) :
    characterInnerProduct (psi : G → ℂ) (fun g => (sign : ℂ) * f g) = 1 := by
  have hmove (a : ℂ) (x y : G → ℂ) :
      characterInnerProduct (fun g => a * x g) y =
        characterInnerProduct x (fun g => a * y g) := by
    unfold characterInnerProduct
    simp only [mul_left_comm, mul_assoc]
  calc
    _ = characterInnerProduct (VirtualCharacter.character (D (Finsupp.single chi 1)))
        (VirtualCharacter.character (D GG)) := by
      rw [hdual, VirtualCharacter.character_zsmul, hformula]
      simp only [VirtualCharacter.character_single, Int.cast_one, one_mul,
        Pi.smul_apply, zsmul_eq_mul]
      change characterInnerProduct (psi : G → ℂ) (fun g => (sign : ℂ) * f g) =
        characterInnerProduct (fun g => (sign : ℂ) * psi g) f
      exact (hmove (sign : ℂ) (psi : G → ℂ) f).symm
    _ = characterInnerProduct (VirtualCharacter.character (Finsupp.single chi 1))
        (VirtualCharacter.character GG) := hiso _ _
    _ = 1 := by
      simpa only [VirtualCharacter.character_single, Int.cast_one, one_mul] using hregular

theorem original_signed_parabolic_pairing {A : Type} [Group A] [Finite A]
    {I : Type*} [Fintype I] (N : Subgroup A) (M : I → Subgroup A)
    (beta : ∀ i, M i →* ℂˣ) (eps : I → ℤ) (chi psi : Irr N)
    (D : VirtualCharacter N →+ VirtualCharacter N)
    (hiso : ∀ x y : VirtualCharacter N,
      characterInnerProduct (VirtualCharacter.character (D x)) (VirtualCharacter.character (D y)) =
        characterInnerProduct (VirtualCharacter.character x) (VirtualCharacter.character y))
    (GG : VirtualCharacter N)
    (hregular : characterInnerProduct (chi : N → ℂ) (VirtualCharacter.character GG) = 1)
    (sign : ℤ) (hdual : D (Finsupp.single chi 1) = sign • Finsupp.single psi 1)
    (hformula : ∀ n : N, VirtualCharacter.character (D GG) n =
      ∑ i, (eps i : ℂ) * originalInduced N (M i) (beta i) n) :
    characterInnerProduct (psi : N → ℂ)
      (fun n => ∑ i, ((sign * eps i : ℤ) : ℂ) * originalInduced N (M i) (beta i) n) = 1 := by
  have h := original_ac_pairing chi psi D hiso GG hregular sign hdual _ (funext hformula)
  simpa only [Int.cast_mul, Finset.mul_sum, mul_assoc] using h

end Feit.B3MixedOriginalACPairingR51
