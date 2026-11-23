import Feit.OrdinaryCyclicPacketMatchingR6
import Feit.OrdinaryCyclicCoefficientReturnsR6
import Feit.OrdinaryNormalPacketFieldR6

/-! Equality of individual matched character fields follows from uniqueness
in both rows and columns and compatibility of ambient quotient returns.
The latter is an explicit reconstruction obligation, not a published input.
Neither individual fixedness nor field equality is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.OrdinaryCyclicMatchedFieldsR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6
open OrdinaryCyclicPacketMatchingR6 OrdinaryCyclicCoefficientReturnsR6
open ExtensionReturnFieldDegree

variable {G : Type} [Group G] [Fintype G]
  (H N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  [IsCyclic (H ⧸ N.subgroupOf H)] (rho : Irr G) (psi : Irr H)
  [Fintype (G ⧸ N →* ℂˣ)]
  (cover : ∀ g : G, ∃ n : N, ∃ h : H, g = (n : G) * (h : G))
  (hself : Nat.card {ell : G ⧸ N →* ℂˣ //
    rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} =
    Nat.card {ell : H ⧸ N.subgroupOf H →* ℂˣ //
      psi.twist (ell.comp (QuotientGroup.mk' (N.subgroupOf H))) = psi})
  (htwist : ∀ ell : G ⧸ N →* ℂˣ,
    characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ)
      (inducedCharacterFunction H (psi : H → ℂ)) =
      if rho.twist (ell.comp (QuotientGroup.mk' N)) = rho then 1 else 0)
  (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H)
  (hN : BrauerRealisationInput N) (hC : BrauerRealisationInput (N.subgroupOf H))

include cover hself htwist in
theorem fixed_iff_of_quotient_returns
    (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi)
    (hentry : entry H N rho psi chi beta = 1)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hreturns :
      (∃ ell : G ⧸ N →* ℂˣ, Irr.galoisConjugate hG sigma rho =
        rho.twist (ell.comp (QuotientGroup.mk' N))) ↔
      (∃ ell : H ⧸ N.subgroupOf H →* ℂˣ, Irr.galoisConjugate hH sigma psi =
        psi.twist (ell.comp (QuotientGroup.mk' (N.subgroupOf H))))) :
    Irr.galoisConjugate hN sigma chi.val = chi.val ↔
      Irr.galoisConjugate hC sigma beta.val = beta.val := by
  have hu := row_and_column_unique H N rho psi cover hself htwist
  have hc := OrdinaryCyclotomicPacketsR6.pairing_eq_of_values
    (lowerInclusion H N) sigma beta.val (Irr.galoisConjugate hC sigma beta.val)
    chi.val (Irr.galoisConjugate hN sigma chi.val)
    (Irr.galoisConjugate_apply hC sigma beta.val)
    (Irr.galoisConjugate_apply hN sigma chi.val)
  constructor
  · intro hfix
    have hr := hreturns.mp (quotient_return_of_fixed N hG hN sigma rho
      chi.val chi.property hfix)
    let betaS : Packet (N.subgroupOf H) psi :=
      ⟨Irr.galoisConjugate hC sigma beta.val,
        transformed_mem_of_quotient_return (N.subgroupOf H) hH hC sigma psi
          beta.val beta.property hr⟩
    rw [hfix] at hc
    have he : entry H N rho psi chi betaS = entry H N rho psi chi beta := by
      apply Nat.cast_injective (R := ℂ)
      rw [entry_restriction, entry_restriction]
      exact hc
    exact congrArg Subtype.val ((hu.1 chi).unique (he.trans hentry) hentry)
  · intro hfix
    have hr := hreturns.mpr (quotient_return_of_fixed (N.subgroupOf H) hH hC sigma psi
      beta.val beta.property hfix)
    let chiS : Packet N rho :=
      ⟨Irr.galoisConjugate hN sigma chi.val,
        transformed_mem_of_quotient_return N hG hN sigma rho chi.val chi.property hr⟩
    rw [hfix] at hc
    have he : entry H N rho psi chiS beta = entry H N rho psi chi beta := by
      apply Nat.cast_injective (R := ℂ)
      rw [entry_restriction, entry_restriction]
      exact hc
    exact congrArg Subtype.val ((hu.2 beta).unique (he.trans hentry) hentry)

include cover hself htwist hN hC in
theorem field_eq_of_quotient_returns
    (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi)
    (hentry : entry H N rho psi chi beta = 1)
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∃ ell : G ⧸ N →* ℂˣ, Irr.galoisConjugate hG sigma rho =
        rho.twist (ell.comp (QuotientGroup.mk' N))) ↔
      (∃ ell : H ⧸ N.subgroupOf H →* ℂˣ, Irr.galoisConjugate hH sigma psi =
        psi.twist (ell.comp (QuotientGroup.mk' (N.subgroupOf H))))) :
    chi.val.field = beta.val.field := by
  have hs : (characterFieldInClosure chi.val).fixingSubgroup =
      (characterFieldInClosure beta.val).fixingSubgroup := by
    ext sigma
    rw [mem_characterFieldInClosure_fixing, mem_characterFieldInClosure_fixing,
      ← Irr.galoisConjugate_eq_self_iff hN, ← Irr.galoisConjugate_eq_self_iff hC]
    exact fixed_iff_of_quotient_returns H N rho psi cover hself htwist
      hG hH hN hC chi beta hentry sigma (hreturns sigma)
  have hf := congrArg (IntermediateField.fixedField (F := ℚ) (E := cyclotomicClosure)) hs
  simp only [InfiniteGalois.fixedField_fixingSubgroup] at hf
  have he := congrArg IntermediateField.lift hf
  simpa only [characterFieldInClosure_lift] using he

include hN hC in
theorem matching_field_eq
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∃ ell : G ⧸ N →* ℂˣ, Irr.galoisConjugate hG sigma rho =
        rho.twist (ell.comp (QuotientGroup.mk' N))) ↔
      (∃ ell : H ⧸ N.subgroupOf H →* ℂˣ, Irr.galoisConjugate hH sigma psi =
        psi.twist (ell.comp (QuotientGroup.mk' (N.subgroupOf H)))))
    (chi : Packet N rho) :
    chi.val.field = (matching H N rho psi cover hself htwist chi).val.field := by
  apply field_eq_of_quotient_returns H N rho psi cover hself htwist hG hH hN hC
    chi (matching H N rho psi cover hself htwist chi) _ hreturns
  have he := matching_pairing_one H N rho psi cover hself htwist chi
  rw [← entry_cast] at he
  exact_mod_cast he

end Feit.OrdinaryCyclicMatchedFieldsR6
