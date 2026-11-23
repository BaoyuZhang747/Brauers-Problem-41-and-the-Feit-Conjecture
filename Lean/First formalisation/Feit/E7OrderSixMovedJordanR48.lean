import Feit.E7OrderSixMovedScalarR48
import Feit.E7OrderSixSelectedJordanR47

/-! Original faithful nine-label order-six branch: opposition-only power
covariance gives the same Jordan character up to its rational central
quotient line. Restriction to the actual normal subgroup kills that line,
so the literal restricted trace is rational. Fixed-parameter field covariance
and the type-A projection dictionary give field fixation of the same parent.
Restriction irreducibility, exact K-valuedness and the final common-return
construction are subsequent original applications, not asserted here. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixMovedJordanR48
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48

variable {C D U W I : Type*} {H : Type}
  [CommGroup C] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (hcentral : ∀ c d, Commute (iota c) d)
  (t eps : C) (heps : eps ^ 2 = 1) (hepsF : sigma eps = eps)
  (ht : sigma t = eps * t)
  (y u : D) (hy12 : y ^ 12 = 1) (hy6 : y ^ 6 = iota eps)
  (hu : u * y * u⁻¹ = y ^ 11) (huF : F u = u)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota t * y) M)
  (hcoprime : ∀ gamma : Gamma, (2 * J.oddExponent gamma + 1).Coprime 12)
  (weyl : ℕ → W) (label : I)
  (hprojection : ∀ m, (2 * m + 1).Coprime 12 → ∀ v,
    J.projection (J.conjugationLabel ((iota t * y) ^ (2 * m + 1))
      (selectedOpposition u (2 * m + 1)) label) v =
      J.projection label (weyl m * v * (weyl m)⁻¹))

include hcentral heps hepsF ht hy12 hy6 hu huF hcoprime hprojection in
theorem original_moved_quotient_twist :
    ∀ gamma : Gamma, ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
      (gamma ((J.character (iota t * y) label).closureValue x) : ℂ) =
        (nu (QuotientGroup.mk' M x) : ℂ) * J.character (iota t * y) label x := by
  intro gamma
  let m := J.oddExponent gamma
  obtain ⟨hc,hg,hpower⟩ := original_moved_lift_power iota hcentral sigma F
    t eps heps hepsF ht y u hy12 hy6 hu huF m (hcoprime gamma)
  refine ⟨J.quotientLine (scalarSign eps (2 * m + 1) * t ^ (2 * m)) hc, ?_⟩
  intro x
  exact E7OrderSixSelectedJordanR47.coefficient_twist_at_selected_power
    iota sigma F (iota t * y) M J gamma
    (scalarSign eps (2 * m + 1) * t ^ (2 * m)) hc
    (selectedOpposition u (2 * m + 1)) hg hpower (weyl m) label
    (hprojection m (hcoprime gamma)) x

include hcentral heps hepsF ht hy12 hy6 hu huF hcoprime hprojection in
theorem original_moved_restricted_field :
    characterField (fun x : M => J.character (iota t * y) label (x : H)) = ⊥ := by
  let chi := J.character (iota t * y) label
  let trace : M → ℂ := fun x => chi (x : H)
  have hf : characterField trace ≤ cyclotomicClosure := by
    apply characterField_le_iff.mpr
    intro x
    simpa only [Irr.closureValue_coe] using (chi.closureValue (x : H)).property
  apply le_antisymm _ bot_le
  apply CanonicalExtensionField.characterField_le_of_numberField_fixed trace ⊥ bot_le hf
  intro gamma x
  have he : characterInField trace hf x = chi.closureValue (x : H) := by
    apply Subtype.ext
    exact (Irr.closureValue_coe chi (x : H)).symm
  rw [he]
  apply Subtype.ext
  obtain ⟨nu,hnu⟩ := original_moved_quotient_twist iota sigma F hcentral t eps
    heps hepsF ht y u hy12 hy6 hu huF M J hcoprime weyl label hprojection gamma.val
  have hquot : QuotientGroup.mk' M (x : H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr x.property
  simpa only [hquot,map_one,Units.val_one,one_mul,Irr.closureValue_coe]
    using hnu (x : H)

/-- Here the fixed original parameter is used, not a false all-label power fix. -/
theorem original_moved_field_parent
    (fieldH : MulAut H) (fieldLabel : Equiv.Perm I) (fieldWeyl : W)
    (hfieldCharacter : ∀ h, J.character (iota t * y) label (fieldH h) =
      J.character (iota t * y) (fieldLabel label) h)
    (hfieldProjection : ∀ v, J.projection (fieldLabel label) v =
      J.projection label (fieldWeyl * v * fieldWeyl⁻¹)) :
    ∀ h, J.character (iota t * y) label (fieldH h) = J.character (iota t * y) label h := by
  have hlabel : fieldLabel label = label := by
    apply J.projection_injective
    funext v
    exact (hfieldProjection v).trans (J.projection_class label v fieldWeyl)
  intro h
  rw [hfieldCharacter,hlabel]

end Feit.E7OrderSixMovedJordanR48
