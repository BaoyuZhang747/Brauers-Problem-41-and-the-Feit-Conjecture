import Feit.B3UnitaryOriginalLangFieldR50
import Feit.EndomorphismFixedPeriodR11
import Feit.CharacterTypes

/-! The Lang correction is inner on the SAME twisted finite group.
Its rationality follows from the original Lang equation and the prime-defined
twisting element. Ordinary characters therefore see the same positive-field
action, including every power, despite the different ambient periods. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryOriginalLangCharacterR50
open B3UnitaryOriginalLangFieldR50

variable {D : Type*} [Group D]

theorem correction_rational (phi : MulAut D) (c r : D) (f : ℕ)
    (hLang : c⁻¹*(phi^f) c=r) (hr : phi r=r) :
    (MulAut.conj r*phi^f) (c⁻¹*phi c)=c⁻¹*phi c := by
  have hFc : (phi^f) c=c*r := by
    have hh := congrArg (fun x : D => c*x) hLang
    simpa only [←mul_assoc,mul_inv_cancel,one_mul] using hh
  have hcomm : (phi^f) (phi c)=phi ((phi^f) c) := by
    exact congrArg (fun a : MulAut D => a c)
      ((pow_succ phi f).symm.trans (pow_succ' phi f))
  change r*(phi^f) (c⁻¹*phi c)*r⁻¹=c⁻¹*phi c
  rw [map_mul,map_inv,hcomm,hFc,map_mul,hr]
  group

def twistedGroup (phi : MulAut D) (r : D) (f : ℕ) : Subgroup D :=
  EndomorphismFixedPeriodR11.fixed (MulAut.conj r*phi^f).toMonoidHom 1

def correctionElement (phi : MulAut D) (c r : D) (f : ℕ)
    (hLang : c⁻¹*(phi^f) c=r) (hr : phi r=r) : twistedGroup phi r f :=
  ⟨c⁻¹*phi c, by
    change (MulAut.conj r*phi^f) (c⁻¹*phi c)=c⁻¹*phi c
    exact correction_rational phi c r f hLang hr⟩

def correctedOnFixed (phi : MulAut D) (c r : D) (f : ℕ)
    (hLang : c⁻¹*(phi^f) c=r) (hr : phi r=r)
    (phiH : MulAut (twistedGroup phi r f)) : MulAut (twistedGroup phi r f) :=
  MulAut.conj (correctionElement phi c r f hLang hr)*phiH

theorem correctedOnFixed_apply (phi : MulAut D) (c r : D) (f : ℕ)
    (hLang : c⁻¹*(phi^f) c=r) (hr : phi r=r)
    (phiH : MulAut (twistedGroup phi r f))
    (hphiH : ∀ x, (phiH x : D)=phi (x : D))
    (x : twistedGroup phi r f) :
    (correctedOnFixed phi c r f hLang hr phiH x : D)=corrected phi c (x : D) := by
  rw [corrected_apply]
  change (c⁻¹*phi c)*(phiH x : D)*(c⁻¹*phi c)⁻¹=_
  rw [hphiH]

theorem original_character_covariance (phi : MulAut D) (c r : D) (f : ℕ)
    (hLang : c⁻¹*(phi^f) c=r) (hr : phi r=r)
    (phiH : MulAut (twistedGroup phi r f)) (chi : Irr (twistedGroup phi r f))
    (x : twistedGroup phi r f) :
    chi (correctedOnFixed phi c r f hLang hr phiH x)=chi (phiH x) :=
  chi.apply_conj (phiH x) (correctionElement phi c r f hLang hr)

theorem original_character_power (phi : MulAut D) (c r : D) (f : ℕ)
    (hLang : c⁻¹*(phi^f) c=r) (hr : phi r=r)
    (phiH : MulAut (twistedGroup phi r f)) (chi : Irr (twistedGroup phi r f))
    (n : ℕ) : ∀ x : twistedGroup phi r f,
    chi (((correctedOnFixed phi c r f hLang hr phiH)^n) x)=chi ((phiH^n) x) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [pow_succ,pow_succ]
    change chi (((correctedOnFixed phi c r f hLang hr phiH)^n)
      (correctedOnFixed phi c r f hLang hr phiH x))=chi ((phiH^n) (phiH x))
    rw [ih]
    change chi ((phiH^n) (correctionElement phi c r f hLang hr * phiH x *
      (correctionElement phi c r f hLang hr)⁻¹))=chi ((phiH^n) (phiH x))
    rw [map_mul,map_mul,map_inv]
    exact chi.apply_conj _ _

set_option pp.maxSteps 20000 in
#check correction_rational
set_option pp.maxSteps 20000 in
#check twistedGroup
set_option pp.maxSteps 20000 in
#check correctionElement
set_option pp.maxSteps 20000 in
#check correctedOnFixed
set_option pp.maxSteps 20000 in
#check correctedOnFixed_apply
set_option pp.maxSteps 20000 in
#check original_character_covariance
set_option pp.maxSteps 20000 in
#check original_character_power
end Feit.B3UnitaryOriginalLangCharacterR50
