import Feit.E7A7OriginalSignedSeriesR44
import Feit.E7A7OriginalCentralFaithfulnessR44
import Feit.E7A7OriginalFamilyR44

/-! The exact central signs and centre faithfulness for the SAME original
44-character series used by the full-actor matched theorem. The literal
normal-group equivalence transports both census and character values; it
does not select a replacement character or assume a downstairs sign. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalSignedCharactersR44
open B3OriginalJordanTwistR44 EndomorphismFixedPeriodR11
open PartitionJordanStringsR3 E7A7OriginalFamilyR44

variable {K D U W : Type*} {H : Type}
  [Field K] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal] [IsCyclic (H ⧸ M)]
  (J : JordanSource (U := U) (W := W) (I := PartitionOf 8) iota sigma F s M)
  (hJ : Function.Injective (J.character s))
  (hminus : sigma (-1) = -1)
  (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
  (hline : ∀ c : fixed sigma.toMonoidHom 1,
    J.quotientLine c.val c.property = lineEquiv c)
  (norm : D →* Kˣ) (hnorm : ∀ c : Kˣ, norm (iota c) = c ^ 2)
  (hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : PartitionOf 8,
    (J.character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s j → ∃ g : D, g * (iota c.val * s) * g⁻¹ = s)
  (n0 : D) (hn0 : F n0 = n0) (hswap : n0 * s * n0⁻¹ = iota (-1) * s)



include hJ hminus hline hnorm hclass hn0 hswap in
theorem original_signed_characters (hodd : (-1 : K) ≠ 1) (EN : Set (Irr M))
    (hocc : ∀ i rho, Irr.LiesAbove M.subtype rho (J.character s i) → rho ∈ EN)
    (hcover : ∀ rho ∈ EN, ∃ i, Irr.LiesAbove M.subtype rho (J.character s i))
    {Fscalar : Type*} [Field Fscalar] [Finite Fscalar]
    (z : Subgroup.center M) (w : Subgroup.center H) (hzw : M.subtype z.val = w.val)
    (scalar : Fscalarˣ →* Subgroup.center H) (hscalar : scalar (-1) = w)
    (v m : ℕ) (hm : Odd m) (hcard : Nat.card Fscalarˣ = 2 ^ (v + 1) * m)
    (duality : Fscalarˣ ≃* (Fscalarˣ →* ℂˣ))
    (inc : Fscalarˣ →* Kˣ) (hinc : Function.Injective inc) (t : Kˣ) (u : Fscalarˣ)
    (hcoordinate : inc u = t ^ 2) (y : D) (hparameter : s = iota t * y)
    (hy : norm y = 1) (e : ℕ)
    (hzero : Even e → t = 1) (hone : Odd e → orderOf t = 2 ^ (v + 2))
    (hcentral : ∀ i c, inc c = norm s →
      (J.character s i).realization.centralCharacter.comp scalar = duality c)
    {N : Type} [Group N] (embedding : N ≃* M)
    (zN : Subgroup.center N) (hzN : zN ≠ 1)
    (hZ : Nat.card (Subgroup.center N) = 2) (hzmap : embedding zN.val = z.val) :
    Nat.card (originalSeries embedding EN) = 44 ∧
      ∀ chi : originalSeries embedding EN,
        chi.val zN.val / chi.val 1 = (-1 : ℂ) ^ e ∧
        (Even e → chi.val.realization.centralCharacter = 1) ∧
        (Odd e → Function.Injective
          (chi.val.realization.representation.comp (Subgroup.center N).subtype)) := by
  obtain ⟨hc, hlabels, hsign⟩ := E7A7OriginalSignedSeriesR44.original_signed_series
    iota sigma F s M J hJ hminus lineEquiv hline norm hnorm hclass n0 hn0 hswap
    hodd EN hocc hcover z w hzw scalar hscalar v m hm hcard duality inc hinc t u
    hcoordinate y hparameter hy e hzero hone hcentral
  refine ⟨(Nat.card_congr (seriesEquiv embedding EN)).trans hc, ?_⟩
  intro chi
  let rho := VirtualFiberProduct.pullbackIrr embedding.symm chi.val
  have hratio := (hsign rho chi.property).2
  have hzval : rho z.val = chi.val zN.val := by
    dsimp only [rho]
    rw [VirtualFiberProduct.pullbackIrr_apply, ← hzmap, embedding.symm_apply_apply]
  have honeval : rho 1 = chi.val 1 := by
    simp only [rho, VirtualFiberProduct.pullbackIrr_apply, map_one]
  rw [hzval, honeval] at hratio
  have hvalue : chi.val.realization.centralCharacter zN = (-1 : ℂˣ) ^ e := by
    apply Units.ext
    rw [chi.val.realization.centralCharacter_coe_eq_character_div_degree,
      chi.val.realization_character]
    simpa only [Irr.apply_one, Irr.degree, Units.val_pow_eq_pow_val, Units.coe_neg_one] using hratio
  refine ⟨hratio, ?_, ?_⟩
  · intro he
    apply E7A7OriginalCentralFaithfulnessR44.trivial_center_of_positive
      chi.val.realization hZ zN hzN
    simpa only [he.neg_one_pow] using hvalue
  · intro he
    apply E7A7OriginalCentralFaithfulnessR44.faithful_center_of_negative
      chi.val.realization hZ zN hzN
    simpa only [he.neg_one_pow] using hvalue

end Feit.E7A7OriginalSignedCharactersR44
