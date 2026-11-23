import Feit.E7OrderSixSelectedJordanR47
import Feit.E7D4OriginalFixedPairR45

/-! The original fixed-component order-six labels give two distinct
constituents and their literal rational, field-stable pair sum. The same
Jordan family supplies component counting and order-twelve covariance;
only the genuinely arbitrary-order constituent count is reused from the
D4-named module. No order-four parameter or power hypothesis is used.
The precise selected-label projection and original source dictionaries
remain explicit; the moved nine require their separate arguments. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalFixedPairR47
open E7D4OriginalSelectedJordanR45 EndomorphismFixedPeriodR11

variable {K D U W I : Type*} {H N : Type}
  [Field K] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W] [Group N]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D)
  (hcentral : ∀ c d, Commute (iota c) d)
  (t eps : Kˣ) (heps : eps ^ 2 = 1) (ht : sigma t = eps * t)
  (y u w : D) (hy12 : y ^ 12 = 1)
  (hu : u * y * u⁻¹ = y ^ 11) (hw : w * y * w⁻¹ = y ^ 7)
  (huF : F u = u) (hwF : F w = w)
  (M : Subgroup H) [M.Normal] [IsCyclic (H ⧸ M)]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota t * y) M)
  (hcoprime : ∀ gamma : Gamma, (2 * J.oddExponent gamma + 1).Coprime 12)
  (weyl : ℕ → W) (label : I)
  (hprojection : ∀ m, (2 * m + 1).Coprime 12 → ∀ v,
    J.projection (J.conjugationLabel ((iota t * y) ^ (2 * m + 1))
      (E7OrderSixSelectedPowersR47.selectedConjugator u w (2 * m + 1)) label) v =
      J.projection label (weyl m * v * (weyl m)⁻¹))
  (fieldH : MulAut H) (fieldLabel : Equiv.Perm I) (p : ℕ) (hp : Odd p)
  (hp12 : p.Coprime 12)
  (hfieldCharacter : ∀ h, J.character (iota t * y) label (fieldH h) =
    J.character ((iota t * y) ^ p) (fieldLabel label) h)
  (fieldWeyl : W)
  (hfieldProjection : ∀ v, J.projection (fieldLabel label) v =
    J.projection label (fieldWeyl * v * fieldWeyl⁻¹))
  (tau : I → I) (htau : Function.Involutive tau)
  (hJ : Function.Injective (J.character (iota t * y)))
  (hminus : sigma (-1) = -1)
  (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
  (hline : ∀ c : fixed sigma.toMonoidHom 1, J.quotientLine c.val c.property = lineEquiv c)
  (norm : D →* Kˣ) (hnorm : ∀ c, norm (iota c) = c ^ 2)
  (hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : I,
    (J.character (iota t * y) i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character (iota t * y) j → ∃ g : D,
        g * (iota c.val * (iota t * y)) * g⁻¹ = iota t * y)
  (nw : D) (hnw : F nw = nw)
  (hswap : nw * (iota t * y) * nw⁻¹ = iota (-1) * (iota t * y))
  (hcomponent : ∀ i w,
    J.projection (J.conjugationLabel (iota t * y) nw i) w = J.projection (tau i) w)
  (hodd : (-1 : K) ≠ 1)

include hcentral heps ht hy12 hu hw huF hwF hp hp12 hcoprime
  hprojection hfieldCharacter hfieldProjection hJ hminus hline hnorm hclass
  hnw hswap hcomponent htau hodd in
theorem original_fixed_pair
    (rho : OrdinaryIrreducibleCharacter N) (phi delta : MulAut N)
    (embedding : N ≃* M) (hfixed : tau label = label)
    (hfieldEmbedding : ∀ n : N, fieldH (embedding n : H) = (embedding (phi n) : H))
    (hregularForm : ∀ g : H, ∃ n : M,
      MulAut.conjNormal g = MulAut.conj n ∨
        MulAut.conjNormal g = MulAut.conj n * MulAut.congr embedding delta)
    (hconstituent : Irr.LiesAbove M.subtype
      (Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm)) (J.character (iota t * y) label)) :
    Irr.ofOrdinary rho ≠ Irr.ofOrdinary (rho.pullbackOfEquiv delta) ∧
    (∀ n : N, J.character (iota t * y) label (embedding n : H) =
      rho.character n + rho.character (delta n)) ∧
    (∀ n : N, ∃ c : ℚ, rho.character n + rho.character (delta n) = (c : ℂ)) ∧
    (∀ n : N, rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n)) := by
  have hcard := E7D4OriginalFixedPairR45.fixed_constituents_card iota sigma F t y M J tau htau hJ hminus
    lineEquiv hline norm hnorm hclass nw hnw hswap hcomponent hodd label hfixed
  obtain ⟨hne,htrace⟩ := E7A7OriginalPairRestrictionR44.literal_pair_sum M
    (MulAut.congr embedding delta) hregularForm (J.character (iota t * y) label)
    (Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm)) hconstituent hcard
  have hdistinct : Irr.ofOrdinary rho ≠ Irr.ofOrdinary (rho.pullbackOfEquiv delta) := by
    intro he
    apply hne
    apply Irr.ext
    intro n
    rw [Irr.automorphism_apply]
    change rho.character (embedding.symm n) =
      rho.character (embedding.symm (embedding (delta (embedding.symm n))))
    rw [embedding.symm_apply_apply]
    exact congrArg (fun chi : Irr N => chi (embedding.symm n)) he
  have hrestriction : ∀ n : N, J.character (iota t * y) label (embedding n : H) =
      rho.character n + rho.character (delta n) := by
    intro n
    have hh := htrace (embedding n)
    change J.character (iota t * y) label (embedding n : H) =
      rho.character (embedding.symm (embedding n)) +
      rho.character (embedding.symm (embedding (delta (embedding.symm (embedding n))))) at hh
    simpa only [embedding.symm_apply_apply] using hh
  refine ⟨hdistinct,hrestriction,?_,?_⟩
  · let chi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm)
    let psi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv (embedding.symm.trans delta))
    have hrestrict : ∀ n : M, J.character (iota t * y) label (n : H) = chi n + psi n := by
      intro n
      change J.character (iota t * y) label (n : H) =
        rho.character (embedding.symm n) + rho.character (delta (embedding.symm n))
      simpa only [embedding.apply_symm_apply] using hrestriction (embedding.symm n)
    have htwist := E7OrderSixSelectedJordanR47.original_order_six_twist
      (iota := iota) (sigma := sigma) (F := F) (M := M)
      (hcentral := hcentral) (t := t) (eps := eps) (heps := heps) (ht := ht)
      (y := y) (u := u) (w := w) (hy12 := hy12) (hu := hu) (hw := hw)
      (huF := huF) (hwF := hwF) J hcoprime weyl label hprojection
    have hh := B3CentralTwistPairR44.rational_pair_sum M
      (J.character (iota t * y) label) chi psi hrestrict htwist
    intro n
    obtain ⟨c, hc⟩ := hh (embedding n)
    refine ⟨c, ?_⟩
    change rho.character (embedding.symm (embedding n)) +
      rho.character (delta (embedding.symm (embedding n))) = (c : ℂ) at hc
    simpa only [embedding.symm_apply_apply] using hc
  · obtain ⟨nu,hnu⟩ := E7OrderSixSelectedJordanR47.original_field_quotient_twist
      (iota := iota) (sigma := sigma) (F := F) (M := M)
      (hcentral := hcentral) (t := t) (eps := eps) (heps := heps) (ht := ht)
      (y := y) (u := u) (w := w) (hy12 := hy12) (hu := hu) (hw := hw)
      (huF := huF) (hwF := hwF) J weyl label hprojection fieldH fieldLabel p hp hp12
      hfieldCharacter fieldWeyl hfieldProjection
    intro n
    have he := hnu (embedding n : H)
    have hquot : QuotientGroup.mk' M (embedding n : H) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (embedding n).property
    rw [hfieldEmbedding, hrestriction, hrestriction, hquot, map_one, Units.val_one, one_mul] at he
    exact he

end Feit.E7OrderSixOriginalFixedPairR47
