import Feit.OrdinaryCyclotomicPacketsR6
import Feit.CyclicRestrictionPacketsR5

/-! An actual coefficient automorphism fixing a normal constituent forces a
quotient-character return of the ambient irreducible. Conversely such a return
preserves membership in the original restriction packet. These use genuine
cyclotomic values and the existing Brauer realization inputs; no reconstruction
of marked parameters or equality of individual fields is assumed. -/

noncomputable section
namespace Feit.OrdinaryCyclicCoefficientReturnsR6

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
  (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (rho : Irr G) (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho)

include hchi in
theorem quotient_return_of_fixed
    (hfix : Irr.galoisConjugate hN sigma chi = chi) :
    ∃ ell : G ⧸ N →* ℂˣ,
      Irr.galoisConjugate hG sigma rho = rho.twist (ell.comp (QuotientGroup.mk' N)) := by
  have hc := (OrdinaryCyclotomicPacketsR6.liesAbove_iff_of_values N.subtype sigma
    chi (Irr.galoisConjugate hN sigma chi) rho (Irr.galoisConjugate hG sigma rho)
    (Irr.galoisConjugate_apply hN sigma chi)
    (Irr.galoisConjugate_apply hG sigma rho)).mpr hchi
  rw [hfix] at hc
  apply (CyclicRestrictionPacketsR5.packets_eq_iff_quotient_twist N rho
    (Irr.galoisConjugate hG sigma rho)).mp
  exact (OrdinaryCliffordOrbitR3.constituents_eq_orbit N rho chi hchi).trans
    (OrdinaryCliffordOrbitR3.constituents_eq_orbit N
      (Irr.galoisConjugate hG sigma rho) chi hc).symm

include hchi in
theorem transformed_mem_of_quotient_return
    (hreturn : ∃ ell : G ⧸ N →* ℂˣ,
      Irr.galoisConjugate hG sigma rho = rho.twist (ell.comp (QuotientGroup.mk' N))) :
    Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma chi) rho := by
  have hc := (OrdinaryCyclotomicPacketsR6.liesAbove_iff_of_values N.subtype sigma
    chi (Irr.galoisConjugate hN sigma chi) rho (Irr.galoisConjugate hG sigma rho)
    (Irr.galoisConjugate_apply hN sigma chi)
    (Irr.galoisConjugate_apply hG sigma rho)).mpr hchi
  obtain ⟨ell, he⟩ := hreturn
  rw [he] at hc
  change characterInnerProduct _
    ((rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ) ∘ N.subtype) ≠ 0 at hc
  rw [CharacterTwistRestrictionR3.irr_character_comp (QuotientGroup.mk' N) N.subtype
    (fun n => (QuotientGroup.eq_one_iff _).mpr n.property) ell rho] at hc
  exact hc

end Feit.OrdinaryCyclicCoefficientReturnsR6
