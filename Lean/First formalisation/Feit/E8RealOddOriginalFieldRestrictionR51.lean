import Feit.InductionTransport

/-! The SAME restricted field automorphism acts by the ambient integer powers.
This square connects the original carrier word to the lower return family;
no full order or splitting of the field lift is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalFieldRestrictionR51

variable {S : Type*} [Group S]

theorem original_field_power_square (M : Subgroup S) (phi : MulAut S)
    (hstable : ∀ s, phi s ∈ M ↔ s ∈ M) (z : ℤ) (x : M) :
    (((InductionTransport.subgroupEquiv phi M M hstable ^ z) x : M) : S) =
      (phi ^ z) (x : S) := by
  let e := InductionTransport.subgroupEquiv phi M M hstable
  have hz : ∀ y : M,
      (((((e, phi) ^ z).1) y : M) : S) = (((e, phi) ^ z).2) (y : S) := by
    apply zpow_induction_left (g := (e, phi))
      (P := fun a : MulAut M × MulAut S => ∀ y : M, ((a.1 y : M) : S) = a.2 (y : S))
    · intro y
      rfl
    · intro a ha y
      exact congrArg phi (ha y)
    · intro a ha y
      exact congrArg phi.symm (ha y)
  simpa using hz x

set_option pp.maxSteps 20000 in
#check original_field_power_square
end Feit.E8RealOddOriginalFieldRestrictionR51
