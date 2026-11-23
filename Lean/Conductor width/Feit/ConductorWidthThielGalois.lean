import Feit.FiniteCyclotomicExponentTests

/-! The literal unit-residue action on the actual complex cyclotomic field.
This reuses the retained zeta-power proof for every root of unity; no new
Galois model or field-identification premise is introduced. -/

noncomputable section
namespace Feit.ConductorWidth.Thiel
variable (m : ℕ) [NeZero m]

def powerAction : (ZMod m)ˣ →* (cyclotomicField m ≃ₐ[ℚ] cyclotomicField m) :=
  (FiniteCyclotomicExponentTests.automorphism m).toMonoidHom

theorem powerAction_injective : Function.Injective (powerAction m) :=
  (FiniteCyclotomicExponentTests.automorphism m).injective

theorem powerAction_root (a : (ZMod m)ˣ) (x : cyclotomicField m) (hx : x ^ m = 1) :
    (powerAction m a x : ℂ) = (x : ℂ) ^ (a : ZMod m).val := by
  exact congrArg (fun y : cyclotomicField m => (y : ℂ))
    (FiniteCyclotomicExponentTests.automorphism_root m a x hx)

theorem powerAction_complex_root (a : (ZMod m)ˣ) (z : ℂ) (hz : z ^ m = 1) :
    (powerAction m a ⟨z, mem_cyclotomicField_of_pow_eq_one hz⟩ : ℂ) =
      z ^ (a : ZMod m).val := by
  apply powerAction_root
  exact Subtype.ext hz

end Feit.ConductorWidth.Thiel
