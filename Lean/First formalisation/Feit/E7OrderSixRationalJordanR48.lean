import Feit.E7OrderSixMovedScalarR48
import Feit.E7OrderSixSelectedJordanR47
import Feit.CyclotomicConjugation
import Feit.CanonicalExtensionField

/-! The rational-lift nine use y itself, with y^6 the central involution.
They do not satisfy the faithful scalar condition sigma(t)=eps*t with t=1.
Reuse the same opposition-only power calculation directly at y. It derives
rational normal restriction, real parent values and the twelfth-cyclotomic
bound from the exact Jordan power/projection dictionary. The chosen exponent
at complex conjugation is the original primitive-root power compatibility,
not a real-character outcome. Original adjoint quotient/source binding is
separate; no field, extension or matched outcome is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixRationalJordanR48
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48
open E7OrderSixSelectedJordanR47

variable {C D U W I : Type*} {H : Type}
  [CommGroup C] [Group D] [Group H] [Finite H] [Group U] [Finite U] [Group W]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (eps : C) (hepsF : sigma eps=eps)
  (y u : D) (hy12 : y^12=1) (hy6 : y^6=iota eps)
  (hu : u*y*u⁻¹=y^11) (huF : F u=u)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U:=U) (W:=W) (I:=I) iota sigma F y M)
  (hcoprime : ∀ gamma : Gamma, (2*J.oddExponent gamma+1).Coprime 12)
  (weyl : ℕ → W) (label : I)
  (hprojection : ∀ m, (2*m+1).Coprime 12 → ∀ v,
    J.projection (J.conjugationLabel (y^(2*m+1)) (selectedOpposition u (2*m+1)) label) v=
      J.projection label (weyl m*v*(weyl m)⁻¹))

include hepsF hy12 hy6 hu huF hcoprime hprojection in
theorem original_parent_quotient_twist (gamma : Gamma) :
    ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
      (gamma ((J.character y label).closureValue x) : ℂ)=
        (nu (QuotientGroup.mk' M x) : ℂ)*J.character y label x := by
  let m := J.oddExponent gamma
  have hc : sigma (scalarSign eps (2*m+1))=scalarSign eps (2*m+1) := by
    unfold scalarSign
    split_ifs <;> simp only [hepsF,map_one]
  refine ⟨J.quotientLine _ hc,?_⟩
  intro x
  exact coefficient_twist_at_selected_power iota sigma F y M J gamma
    (scalarSign eps (2*m+1)) hc (selectedOpposition u (2*m+1))
    (selected_opposition_fixed F u huF _) (original_moved_power iota eps y u hy12 hy6 hu _ (hcoprime gamma))
    (weyl m) label (hprojection m (hcoprime gamma)) x

include hy12 hy6 hu huF hcoprime hprojection in
theorem original_parent_fixed_of_residue (gamma : Gamma)
    (hresidue : (2*J.oddExponent gamma+1)%12=1 ∨ (2*J.oddExponent gamma+1)%12=11) (x : H) :
    (gamma ((J.character y label).closureValue x) : ℂ)=J.character y label x := by
  let m := J.oddExponent gamma
  let g := selectedOpposition u (2*m+1)
  have hs : scalarSign eps (2*m+1)=1 := by
    rcases hresidue with h|h <;> simp [scalarSign,m,h]
  have hp := original_moved_power iota eps y u hy12 hy6 hu (2*m+1) (hcoprime gamma)
  rw [hs,map_one,one_mul] at hp
  have hlabel := selected_label_fixed iota sigma F y M J m g (weyl m) label
    (hprojection m (hcoprime gamma))
  have hc := congrArg (fun chi : Irr H => chi x)
    (J.conjugation_character (y^(2*m+1)) g (selected_opposition_fixed F u huF _) label)
  rw [hp,hlabel] at hc
  rw [J.power_character,coefficient_label_fixed iota sigma F y M J gamma label]
  exact hc.symm

include hepsF hy12 hy6 hu huF hcoprime hprojection in
theorem original_normal_trace_rational :
    characterField (fun n : M => J.character y label (n : H))=⊥ := by
  let chi := J.character y label
  let trace : M → ℂ := fun n => chi (n : H)
  have hf : characterField trace≤cyclotomicClosure := by
    apply characterField_le_iff.mpr
    intro n
    simpa only [Irr.closureValue_coe] using (chi.closureValue (n : H)).property
  apply le_antisymm _ bot_le
  apply CanonicalExtensionField.characterField_le_of_numberField_fixed trace ⊥ bot_le hf
  intro gamma n
  have he : characterInField trace hf n=chi.closureValue (n : H) := by
    apply Subtype.ext
    exact (Irr.closureValue_coe chi (n : H)).symm
  rw [he]
  apply Subtype.ext
  obtain ⟨nu,hnu⟩ := original_parent_quotient_twist iota sigma F eps hepsF y u hy12 hy6 hu huF
    M J hcoprime weyl label hprojection gamma.val
  have hquot : QuotientGroup.mk' M (n : H)=1 := (QuotientGroup.eq_one_iff _).mpr n.property
  simpa only [hquot,map_one,Units.val_one,one_mul,Irr.closureValue_coe] using hnu (n : H)

include hy12 hy6 hu huF hcoprime hprojection in
theorem original_parent_real
    (hconjugation : (2*J.oddExponent closureConjugation+1)%12=11) (x : H) :
    star (J.character y label x)=J.character y label x := by
  have h := original_parent_fixed_of_residue iota sigma F eps y u hy12 hy6 hu huF M J
    hcoprime weyl label hprojection closureConjugation (Or.inr hconjugation) x
  simpa only [closureConjugation_coe,Irr.closureValue_coe] using h

include hy12 hy6 hu huF hcoprime hprojection in
theorem original_parent_twelfth_bound
    (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi 12)
    (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*J.oddExponent gamma+1)) :
    (J.character y label).field≤cyclotomicField 12 := by
  let chi := J.character y label
  have hf : characterField (chi : H → ℂ)≤cyclotomicClosure := by
    apply characterField_le_iff.mpr
    intro x
    simpa only [Irr.closureValue_coe] using (chi.closureValue x).property
  have hxiK : (xi : ℂ)∈cyclotomicField 12 := mem_cyclotomicField_of_pow_eq_one (by
    simpa only [IntermediateField.coe_pow,OneMemClass.coe_one] using
      congrArg (fun z : cyclotomicClosure => (z : ℂ)) hxi.pow_eq_one)
  apply CanonicalExtensionField.characterField_le_of_numberField_fixed
    (chi : H → ℂ) (cyclotomicField 12) (cyclotomicField_le_closure (by decide)) hf
  intro gamma x
  have hfix : gamma.val xi=xi :=
    (IntermediateField.mem_fixingSubgroup_iff _ gamma.val).mp gamma.property xi
      ((IntermediateField.mem_restrict _ xi).mpr hxiK)
  let n := 2*J.oddExponent gamma.val+1
  have hp : xi^n=xi^1 := (hExponent gamma.val).symm.trans (hfix.trans (pow_one xi).symm)
  rw [pow_eq_pow_mod n hxi.pow_eq_one,pow_eq_pow_mod 1 hxi.pow_eq_one] at hp
  have hn : n%12=1 := hxi.pow_inj (Nat.mod_lt _ (by decide)) (by decide) hp
  have he : characterInField (chi : H → ℂ) hf x=chi.closureValue x := by
    apply Subtype.ext
    exact (Irr.closureValue_coe chi x).symm
  rw [he]
  apply Subtype.ext
  exact (original_parent_fixed_of_residue iota sigma F eps y u hy12 hy6 hu huF M J
    hcoprime weyl label hprojection gamma.val (Or.inl hn) x).trans (Irr.closureValue_coe chi x).symm

end Feit.E7OrderSixRationalJordanR48
