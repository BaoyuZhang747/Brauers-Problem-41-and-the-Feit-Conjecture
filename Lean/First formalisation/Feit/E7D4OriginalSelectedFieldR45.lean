import Feit.E7D4OriginalSelectedJordanR45
import Feit.E7A7OriginalPairRestrictionR44

/-! Field covariance on the SAME original D4 Jordan family. Only the
selected power transporter is used; component labels may still move.
The literal restriction then kills the same quotient line. No field-pair
or coefficient-rationality conclusion is an input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalSelectedFieldR45
open E7D4OriginalSelectedJordanR45

variable {C D U W I : Type*} {H N : Type}
  [CommGroup C] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W] [Group N]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (hcentral : ∀ c d, Commute (iota c) d)
  (t eps : C) (heps : eps ^ 2 = 1) (ht : sigma t = eps * t)
  (y r : D) (hy4 : y ^ 4 = 1) (hr : r * y ^ 3 * r⁻¹ = y) (hrF : F r = r)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota t * y) M)
  (weyl : ℕ → W)
  (hprojection : ∀ m i w,
    J.projection (J.conjugationLabel ((iota t * y) ^ (2 * m + 1)) (selectedInverter r m) i) w =
      J.projection i (weyl m * w * (weyl m)⁻¹))
  (fieldH : MulAut H) (fieldLabel : Equiv.Perm I) (p : ℕ) (hp : Odd p)
  (hfieldCharacter : ∀ i h, J.character (iota t * y) i (fieldH h) =
    J.character ((iota t * y) ^ p) (fieldLabel i) h)
  (fieldWeyl : W)
  (hfieldProjection : ∀ i w, J.projection (fieldLabel i) w =
    J.projection i (fieldWeyl * w * fieldWeyl⁻¹))

include hfieldProjection in
theorem field_label_fixed (i : I) : fieldLabel i = i := by
  apply J.projection_injective
  funext w
  exact (hfieldProjection i w).trans (J.projection_class i w fieldWeyl)

include hcentral heps ht hy4 hr hrF hp hprojection hfieldCharacter hfieldProjection in
theorem original_field_quotient_twist (i : I) :
    ∃ nu : H ⧸ M →* ℂˣ, ∀ h : H,
      J.character (iota t * y) i (fieldH h) =
        (nu (QuotientGroup.mk' M h) : ℂ) * J.character (iota t * y) i h := by
  obtain ⟨m, hm⟩ := hp
  have hpm : p = 2 * m + 1 := by omega
  have hc := B3CentralScalarPowersR44.even_scalar_fixed sigma t eps heps ht m
  have hg : F (selectedInverter r m) = selectedInverter r m := by
    by_cases he : Even m
    · simp only [selectedInverter, if_pos he, map_one]
    · simpa only [selectedInverter, if_neg he] using hrF
  have hconj := selected_label_fixed iota sigma F (iota t * y) M J
    m (selectedInverter r m) (weyl m) (hprojection m) i
  have hcent := central_label_fixed iota sigma F (iota t * y) M J (t ^ (2 * m)) hc i
  have hfield := field_label_fixed iota sigma F t y M J fieldLabel fieldWeyl hfieldProjection i
  have hchar := J.conjugation_character ((iota t * y) ^ (2 * m + 1))
    (selectedInverter r m) hg i
  rw [selected_power iota hcentral t y r hy4 hr m, hconj] at hchar
  refine ⟨J.quotientLine (t ^ (2 * m)) hc, ?_⟩
  intro h
  calc
    J.character (iota t * y) i (fieldH h) = J.character ((iota t * y) ^ (2 * m + 1)) i h := by
      rw [hfieldCharacter, hpm, hfield]
    _ = J.character (iota (t ^ (2 * m)) * (iota t * y)) i h :=
      (congrArg (fun chi : Irr H => chi h) hchar).symm
    _ = (J.quotientLine (t ^ (2 * m)) hc (QuotientGroup.mk' M h) : ℂ) *
        J.character (iota t * y) i h := by
      simpa only [hcent] using J.central_character (t ^ (2 * m)) hc i h

variable (rho : OrdinaryIrreducibleCharacter N) (phi delta : MulAut N)
  (embedding : N ≃* M) (label : I)
  (hrestriction : ∀ n : N, J.character (iota t * y) label (embedding n : H) =
    rho.character n + rho.character (delta n))
  (hfieldEmbedding : ∀ n : N, fieldH (embedding n : H) = (embedding (phi n) : H))

include hcentral heps ht hy4 hr hrF hprojection hrestriction in
theorem original_rational_pair : ∀ n : N, ∃ c : ℚ,
    rho.character n + rho.character (delta n) = (c : ℂ) := by
  let chi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm)
  let psi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv (embedding.symm.trans delta))
  have hrestrict : ∀ n : M, J.character (iota t * y) label (n : H) = chi n + psi n := by
    intro n
    change J.character (iota t * y) label (n : H) =
      rho.character (embedding.symm n) + rho.character (delta (embedding.symm n))
    simpa only [embedding.apply_symm_apply] using hrestriction (embedding.symm n)
  have hh := B3CentralTwistPairR44.rational_pair_sum M
    (J.character (iota t * y) label) chi psi hrestrict
    (original_order_four_twist (iota := iota) (sigma := sigma) (F := F) (M := M)
      (hcentral := hcentral) (t := t) (eps := eps) (heps := heps) (ht := ht)
      y r hy4 hr hrF J weyl hprojection label)
  intro n
  obtain ⟨c, hc⟩ := hh (embedding n)
  refine ⟨c, ?_⟩
  change rho.character (embedding.symm (embedding n)) +
    rho.character (delta (embedding.symm (embedding n))) = (c : ℂ) at hc
  simpa only [embedding.symm_apply_apply] using hc

include hcentral heps ht hy4 hr hrF hp hprojection hfieldCharacter hfieldProjection
  hrestriction hfieldEmbedding in
theorem original_field_pair : ∀ n : N,
    rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n) := by
  obtain ⟨nu,hnu⟩ := original_field_quotient_twist iota sigma F hcentral t eps heps ht
    y r hy4 hr hrF M J weyl hprojection fieldH fieldLabel p hp hfieldCharacter
    fieldWeyl hfieldProjection label
  intro n
  have he := hnu (embedding n : H)
  have hquot : QuotientGroup.mk' M (embedding n : H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (embedding n).property
  rw [hfieldEmbedding, hrestriction, hrestriction, hquot, map_one, Units.val_one, one_mul] at he
  exact he

end Feit.E7D4OriginalSelectedFieldR45
