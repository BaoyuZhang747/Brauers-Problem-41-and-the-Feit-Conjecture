import Feit.E7OrderSixRationalJordanR48
import Feit.ComponentQuotientDescent
import Feit.AbelianTwoExtensionDegree

/-! The same rational-lift Jordan parent descends to the original adjoint
quotient. Its original normal restriction is rational by the native Jordan
calculation. The actual quotient of order two then gives degree at most two
by the retained extension-degree theorem; reality and the twelfth-cyclotomic
bound are transported from the same parent. No quadratic/real/rational field
outcome is supplied. Kernel triviality and literal quotient/normal maps are
explicit original central-character/group dictionaries; their source binding
and the exact Q(sqrt3) equality are not claimed by this consumer. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixAdjointParentR48
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48 E7OrderSixRationalJordanR48
open scoped IsMulCommutative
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

variable (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi 12)
  (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*J.oddExponent gamma+1))
  (hconjugation : (2*J.oddExponent closureConjugation+1)%12=11)
  {Abar : Type} [Group Abar] [Finite Abar]
  (pi : H →* Abar) (hpi : Function.Surjective pi)
  (hkernel : pi.ker ≤ (J.character y label).realization.representation.ker)
  (S : Subgroup Abar) [S.Normal] [IsCyclic (Abar ⧸ S)]
  (normalMap : M →* S) (hNormalSurjective : Function.Surjective normalMap)
  (hNormal : ∀ m : M, (normalMap m : Abar)=pi (m : H))
  (rho : Irr S) (hRestriction : ∀ m : M, J.character y label (m : H)=rho (normalMap m))
  (hindex : Nat.card (Abar ⧸ S)=2) (hBrauer : BrauerRealisationInput Abar)

include hepsF hy12 hy6 hu huF hcoprime hprojection hxi hExponent hconjugation
  hpi hkernel hNormalSurjective hNormal hRestriction hindex hBrauer in
theorem original_descended_parent_data :
    rho.field=⊥ ∧
    ∃ chiD : OrdinaryIrreducibleCharacter Abar,
      (∀ h : H, chiD.character (pi h)=J.character y label h) ∧
      (∀ n : S, chiD.character (n : Abar)=rho n) ∧
      (∀ a : Abar, star (chiD.character a)=chiD.character a) ∧
      chiD.field≤cyclotomicField 12 ∧ Module.finrank ℚ chiD.field≤2 := by
  let chi := J.character y label
  have hnormalQ := original_normal_trace_rational iota sigma F eps hepsF y u hy12 hy6 hu huF
    M J hcoprime weyl label hprojection
  have hrho : rho.field=⊥ := by
    have he := characterField_comp_eq_of_surjective (rho : S → ℂ) normalMap hNormalSurjective
    have hf : (rho : S → ℂ) ∘ normalMap=(fun m : M => J.character y label (m : H)) :=
      funext (fun m => (hRestriction m).symm)
    rw [hf] at he
    exact he.symm.trans hnormalQ
  let chiD := chi.realization.descend pi hpi hkernel
  have hD (h : H) : chiD.character (pi h)=chi h := by
    rw [OrdinaryIrreducibleCharacter.descend_character_apply,Irr.realization_character]
  have hDS (n : S) : chiD.character (n : Abar)=rho n := by
    obtain ⟨m,rfl⟩ := hNormalSurjective n
    rw [hNormal,hD]
    exact hRestriction m
  have hreal (a : Abar) : star (chiD.character a)=chiD.character a := by
    obtain ⟨h,rfl⟩ := hpi a
    rw [hD]
    exact original_parent_real iota sigma F eps y u hy12 hy6 hu huF M J
      hcoprime weyl label hprojection hconjugation h
  have hfield : chiD.field≤cyclotomicField 12 := by
    rw [OrdinaryIrreducibleCharacter.descend_field,Irr.realization_field]
    exact original_parent_twelfth_bound iota sigma F eps y u hy12 hy6 hu huF M J
      hcoprime weyl label hprojection xi hxi hExponent
  let X : CharacterExtensions S rho := ⟨Irr.ofOrdinary chiD,hDS⟩
  have hQ : IsPGroup 2 (Abar ⧸ S) := IsPGroup.of_card (show Nat.card (Abar ⧸ S)=2^1 by simpa using hindex)
  have hd := AbelianTwoExtensionDegree.finrank_dvd_of_rational S rho X hrho hBrauer hQ
  rw [hindex] at hd
  have hdegree : Module.finrank ℚ chiD.field≤2 := Nat.le_of_dvd (by decide) hd
  exact ⟨hrho,chiD,hD,hDS,hreal,hfield,hdegree⟩

end Feit.E7OrderSixAdjointParentR48
