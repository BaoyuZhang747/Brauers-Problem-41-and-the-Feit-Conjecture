import Feit.E7OrderSixSelectedPowersR47
import Feit.E7D4OriginalSelectedJordanR45

/-! Order-twelve power covariance for the SAME Jordan character family.
The uniform-projection condition is imposed only at the chosen fixed
component label. It does not assert that the factor-swapping transporter
fixes the nine moved-label packets. Published Jordan covariance, rational
representatives, and the precise type-A projection dictionary remain
explicit source applications. No character invariance is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixSelectedJordanR47
open E7D4OriginalSelectedJordanR45 E7OrderSixSelectedPowersR47

variable {C D U W I : Type*} {H : Type}
  [CommGroup C] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (s : D) (M : Subgroup H) [M.Normal]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F s M)

theorem selected_label_fixed (m : ℕ) (g : D) (w0 : W) (i : I)
    (hprojection : ∀ w,
      J.projection (J.conjugationLabel (s ^ (2 * m + 1)) g i) w =
        J.projection i (w0 * w * w0⁻¹)) :
    J.conjugationLabel (s ^ (2 * m + 1)) g i = i := by
  apply J.projection_injective
  funext w
  exact (hprojection w).trans (J.projection_class i w w0)

theorem coefficient_twist_at_selected_power (gamma : Gamma)
    (c : C) (hc : sigma c = c) (g : D) (hg : F g = g)
    (hpower : g * s ^ (2 * J.oddExponent gamma + 1) * g⁻¹ = iota c * s)
    (w0 : W) (i : I)
    (hprojection : ∀ w,
      J.projection (J.conjugationLabel (s ^ (2 * J.oddExponent gamma + 1)) g i) w =
        J.projection i (w0 * w * w0⁻¹)) (x : H) :
    (gamma ((J.character s i).closureValue x) : ℂ) =
      (J.quotientLine c hc (QuotientGroup.mk' M x) : ℂ) * J.character s i x := by
  have hcoeff := coefficient_label_fixed iota sigma F s M J gamma i
  have hconj := selected_label_fixed iota sigma F s M J (J.oddExponent gamma) g w0 i hprojection
  have hcent := central_label_fixed iota sigma F s M J c hc i
  have hchar := congrArg (fun chi : Irr H => chi x)
    (J.conjugation_character (s ^ (2 * J.oddExponent gamma + 1)) g hg i)
  rw [hpower, hconj] at hchar
  calc
    (gamma ((J.character s i).closureValue x) : ℂ) =
        J.character (s ^ (2 * J.oddExponent gamma + 1)) i x := by
      rw [J.power_character, hcoeff]
    _ = J.character (iota c * s) i x := hchar.symm
    _ = (J.quotientLine c hc (QuotientGroup.mk' M x) : ℂ) * J.character s i x := by
      simpa only [hcent] using J.central_character c hc i x

variable (hcentral : ∀ c d, Commute (iota c) d)
  (t eps : C) (heps : eps ^ 2 = 1) (ht : sigma t = eps * t)
  (y u w : D) (hy12 : y ^ 12 = 1)
  (hu : u * y * u⁻¹ = y ^ 11) (hw : w * y * w⁻¹ = y ^ 7)
  (huF : F u = u) (hwF : F w = w)

include hcentral heps ht hy12 hu hw huF hwF in
theorem original_order_six_twist
    (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota t * y) M)
    (hcoprime : ∀ gamma : Gamma, (2 * J.oddExponent gamma + 1).Coprime 12)
    (weyl : ℕ → W) (label : I)
    (hprojection : ∀ m, (2 * m + 1).Coprime 12 → ∀ v,
      J.projection (J.conjugationLabel ((iota t * y) ^ (2 * m + 1))
        (selectedConjugator u w (2 * m + 1)) label) v =
        J.projection label (weyl m * v * (weyl m)⁻¹)) :
    ∀ gamma : Gamma, ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
      (gamma ((J.character (iota t * y) label).closureValue x) : ℂ) =
        (nu (QuotientGroup.mk' M x) : ℂ) * J.character (iota t * y) label x := by
  intro gamma
  let m := J.oddExponent gamma
  obtain ⟨hc, hg, hpower⟩ := original_lift_power iota hcentral sigma F t eps heps ht
    y u w hy12 hu hw huF hwF m (hcoprime gamma)
  refine ⟨J.quotientLine (t ^ (2 * m)) hc, ?_⟩
  intro x
  exact coefficient_twist_at_selected_power iota sigma F (iota t * y) M J gamma
    (t ^ (2 * m)) hc (selectedConjugator u w (2 * m + 1)) hg hpower
    (weyl m) label (hprojection m (hcoprime gamma)) x

include hcentral heps ht hy12 hu hw huF hwF in
theorem original_field_quotient_twist
    (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota t * y) M)
    (weyl : ℕ → W) (label : I)
    (hprojection : ∀ m, (2 * m + 1).Coprime 12 → ∀ v,
      J.projection (J.conjugationLabel ((iota t * y) ^ (2 * m + 1))
        (selectedConjugator u w (2 * m + 1)) label) v =
        J.projection label (weyl m * v * (weyl m)⁻¹))
    (fieldH : MulAut H) (fieldLabel : Equiv.Perm I) (p : ℕ)
    (hp : Odd p) (hp12 : p.Coprime 12)
    (hfieldCharacter : ∀ h, J.character (iota t * y) label (fieldH h) =
      J.character ((iota t * y) ^ p) (fieldLabel label) h)
    (fieldWeyl : W)
    (hfieldProjection : ∀ v, J.projection (fieldLabel label) v =
      J.projection label (fieldWeyl * v * fieldWeyl⁻¹)) :
    ∃ nu : H ⧸ M →* ℂˣ, ∀ h : H,
      J.character (iota t * y) label (fieldH h) =
        (nu (QuotientGroup.mk' M h) : ℂ) * J.character (iota t * y) label h := by
  obtain ⟨m, hm⟩ := hp
  have hpm : p = 2 * m + 1 := by omega
  have hn : (2 * m + 1).Coprime 12 := hpm ▸ hp12
  obtain ⟨hc, hg, hpower⟩ := original_lift_power iota hcentral sigma F t eps heps ht
    y u w hy12 hu hw huF hwF m hn
  have hconj := selected_label_fixed iota sigma F (iota t * y) M J m
    (selectedConjugator u w (2 * m + 1)) (weyl m) label (hprojection m hn)
  have hcent := central_label_fixed iota sigma F (iota t * y) M J (t ^ (2 * m)) hc label
  have hfield : fieldLabel label = label := by
    apply J.projection_injective
    funext v
    exact (hfieldProjection v).trans (J.projection_class label v fieldWeyl)
  have hchar := J.conjugation_character ((iota t * y) ^ (2 * m + 1))
    (selectedConjugator u w (2 * m + 1)) hg label
  rw [hpower, hconj] at hchar
  refine ⟨J.quotientLine (t ^ (2 * m)) hc, ?_⟩
  intro h
  calc
    J.character (iota t * y) label (fieldH h) =
        J.character ((iota t * y) ^ (2 * m + 1)) label h := by
      rw [hfieldCharacter, hpm, hfield]
    _ = J.character (iota (t ^ (2 * m)) * (iota t * y)) label h :=
      (congrArg (fun chi : Irr H => chi h) hchar).symm
    _ = (J.quotientLine (t ^ (2 * m)) hc (QuotientGroup.mk' M h) : ℂ) *
        J.character (iota t * y) label h := by
      simpa only [hcent] using J.central_character (t ^ (2 * m)) hc label h

end Feit.E7OrderSixSelectedJordanR47
