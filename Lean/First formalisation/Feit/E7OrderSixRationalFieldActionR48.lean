import Feit.E7OrderSixRationalJordanR48

/-! The actual field action in the rational-lift nine. The original p-power
and selected type-A projection formulas give a quotient-line twist for
all four prime residues, hence invariance of the literal normal trace.
For p=1 or11 modulo12 the same parent itself is fixed, using the actual
parameter return rather than assuming quotientLine(1)=1. No field-action
character outcome is an input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixRationalFieldActionR48
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48 E7OrderSixSelectedJordanR47
variable {C D U W I : Type*} {H : Type}
  [CommGroup C] [Group D] [Group H] [Finite H] [Group U] [Finite U] [Group W]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (eps : C) (hepsF : sigma eps=eps)
  (y u : D) (hy12 : y^12=1) (hy6 : y^6=iota eps)
  (hu : u*y*u⁻¹=y^11) (huF : F u=u)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U:=U) (W:=W) (I:=I) iota sigma F y M)
  (weyl : ℕ → W) (label : I)
  (hprojection : ∀ m, (2*m+1).Coprime 12 → ∀ v,
    J.projection (J.conjugationLabel (y^(2*m+1)) (selectedOpposition u (2*m+1)) label) v=
      J.projection label (weyl m*v*(weyl m)⁻¹))

variable (fieldH : MulAut H) (fieldLabel : Equiv.Perm I) (fieldWeyl : W)
  (p : ℕ) (hp : Odd p) (hp12 : p.Coprime 12)
  (hfieldCharacter : ∀ h, J.character y label (fieldH h)=J.character (y^p) (fieldLabel label) h)
  (hfieldProjection : ∀ v, J.projection (fieldLabel label) v=
    J.projection label (fieldWeyl*v*fieldWeyl⁻¹))

include hepsF hy12 hy6 hu huF hprojection hp hp12 hfieldCharacter hfieldProjection in
theorem original_field_quotient_twist :
    ∃ nu : H ⧸ M →* ℂˣ, ∀ h : H,
      J.character y label (fieldH h)=(nu (QuotientGroup.mk' M h) : ℂ)*J.character y label h := by
  obtain ⟨m,hm⟩ := hp
  have hpm : p=2*m+1 := by omega
  have hn : (2*m+1).Coprime 12 := hpm ▸ hp12
  have hc : sigma (scalarSign eps (2*m+1))=scalarSign eps (2*m+1) := by
    unfold scalarSign
    split_ifs <;> simp only [hepsF,map_one]
  have hconj := selected_label_fixed iota sigma F y M J m
    (selectedOpposition u (2*m+1)) (weyl m) label (hprojection m hn)
  have hcent := central_label_fixed iota sigma F y M J _ hc label
  have hfield : fieldLabel label=label := by
    apply J.projection_injective
    funext v
    exact (hfieldProjection v).trans (J.projection_class label v fieldWeyl)
  have hchar := J.conjugation_character (y^(2*m+1))
    (selectedOpposition u (2*m+1)) (selected_opposition_fixed F u huF _) label
  rw [original_moved_power iota eps y u hy12 hy6 hu _ hn,hconj] at hchar
  refine ⟨J.quotientLine _ hc,?_⟩
  intro h
  calc
    J.character y label (fieldH h)=J.character (y^(2*m+1)) label h := by
      rw [hfieldCharacter,hpm,hfield]
    _=J.character (iota (scalarSign eps (2*m+1))*y) label h :=
      (congrArg (fun chi : Irr H => chi h) hchar).symm
    _=(J.quotientLine _ hc (QuotientGroup.mk' M h) : ℂ)*J.character y label h := by
      simpa only [hcent] using J.central_character _ hc label h

include hepsF hy12 hy6 hu huF hprojection hp hp12 hfieldCharacter hfieldProjection in
theorem original_normal_field_invariant (n : M) :
    J.character y label (fieldH (n : H))=J.character y label (n : H) := by
  obtain ⟨nu,hnu⟩ := original_field_quotient_twist iota sigma F eps hepsF y u hy12 hy6 hu huF
    M J weyl label hprojection fieldH fieldLabel fieldWeyl p hp hp12 hfieldCharacter hfieldProjection
  have hq : QuotientGroup.mk' M (n : H)=1 := (QuotientGroup.eq_one_iff _).mpr n.property
  simpa only [hq,map_one,Units.val_one,one_mul] using hnu (n : H)

include hy12 hy6 hu huF hprojection hp hp12 hfieldCharacter hfieldProjection in
theorem original_parent_field_fixed (hresidue : p%12=1 ∨ p%12=11) (h : H) :
    J.character y label (fieldH h)=J.character y label h := by
  obtain ⟨m,hm⟩ := hp
  have hpm : p=2*m+1 := by omega
  have hn : (2*m+1).Coprime 12 := hpm ▸ hp12
  have hs : scalarSign eps (2*m+1)=1 := by
    rcases hresidue with hr|hr <;> simp [scalarSign,← hpm,hr]
  have hpower := original_moved_power iota eps y u hy12 hy6 hu (2*m+1) hn
  rw [hs,map_one,one_mul] at hpower
  have hconj := selected_label_fixed iota sigma F y M J m
    (selectedOpposition u (2*m+1)) (weyl m) label (hprojection m hn)
  have hfield : fieldLabel label=label := by
    apply J.projection_injective
    funext v
    exact (hfieldProjection v).trans (J.projection_class label v fieldWeyl)
  have hchar := J.conjugation_character (y^(2*m+1))
    (selectedOpposition u (2*m+1)) (selected_opposition_fixed F u huF _) label
  rw [hpower,hconj] at hchar
  rw [hfieldCharacter,hpm,hfield]
  exact (congrArg (fun chi : Irr H => chi h) hchar).symm

end Feit.E7OrderSixRationalFieldActionR48
