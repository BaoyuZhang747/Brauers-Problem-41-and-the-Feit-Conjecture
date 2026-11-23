import Feit.CyclicQuotientHomTwistR5
import Feit.CyclicRestrictionCountsR4
import Feit.CharacterTwistRestrictionR3

/-! Equality of actual restriction packets for a cyclic normal quotient is
equivalent to an actual quotient-character twist. Multiplicity one and the
constructed integral character expansion first recover the whole restricted
function. Its nonzero self Hom then supplies the genuine quotient Hom twist.
No packet-to-twist implication is an input, and no source-label identification
or manuscript coset formula is asserted. -/

noncomputable section
namespace Feit.CyclicRestrictionPacketsR5
open Representation WreathTensor

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] (χ ψ : Irr G)

theorem restriction_eq_of_packets_eq
    (hp : {θ : Irr N | Irr.LiesAbove N.subtype θ χ} =
      {θ : Irr N | Irr.LiesAbove N.subtype θ ψ}) :
    (χ : G → ℂ) ∘ N.subtype = (ψ : G → ℂ) ∘ N.subtype := by
  have hv : OrdinaryVirtualExpansionR2.character (χ.realization.representation.comp N.subtype) =
      OrdinaryVirtualExpansionR2.character (ψ.realization.representation.comp N.subtype) := by
    apply Finsupp.ext
    intro θ
    have hh : Irr.LiesAbove N.subtype θ χ ↔ Irr.LiesAbove N.subtype θ ψ :=
      Set.ext_iff.mp hp θ
    have hc : characterInnerProduct (θ : N → ℂ) ((χ : G → ℂ) ∘ N.subtype) =
        characterInnerProduct (θ : N → ℂ) ((ψ : G → ℂ) ∘ N.subtype) := by
      by_cases ha : Irr.LiesAbove N.subtype θ χ
      · rw [CyclicOrdinaryRestrictionR3.pairing_eq_one N χ θ ha,
          CyclicOrdinaryRestrictionR3.pairing_eq_one N ψ θ (hh.mp ha)]
      · exact (not_ne_iff.mp ha).trans (not_ne_iff.mp (mt hh.mpr ha)).symm
    have hχ := OrdinaryVirtualExpansionR2.coefficient_pairing
      (χ.realization.representation.comp N.subtype) θ
    have hψ := OrdinaryVirtualExpansionR2.coefficient_pairing
      (ψ.realization.representation.comp N.subtype) θ
    change (_ : ℂ) = characterInnerProduct (θ : N → ℂ)
      (χ.realization.character ∘ N.subtype) at hχ
    change (_ : ℂ) = characterInnerProduct (θ : N → ℂ)
      (ψ.realization.character ∘ N.subtype) at hψ
    rw [Irr.realization_character] at hχ hψ
    exact_mod_cast hχ.trans (hc.trans hψ.symm)
  have he := congrArg VirtualCharacter.character hv
  rw [OrdinaryVirtualExpansionR2.character_values,
    OrdinaryVirtualExpansionR2.character_values] at he
  change χ.realization.character ∘ N.subtype = ψ.realization.character ∘ N.subtype at he
  simpa only [Irr.realization_character] using he

theorem exists_quotient_twist_of_restriction_eq
    (hr : (χ : G → ℂ) ∘ N.subtype = (ψ : G → ℂ) ∘ N.subtype) :
    ∃ ell : G ⧸ N →* ℂˣ, ψ = χ.twist (ell.comp (QuotientGroup.mk' N)) := by
  let R := χ.realization.representation
  let S := ψ.realization.representation
  let : IsIrreducible R := χ.realization.irreducible
  let : IsIrreducible S := ψ.realization.irreducible
  let : Nonempty (Fin χ.realization.dimension) := ⟨⟨0, χ.realization.degree_pos⟩⟩
  have hc : Representation.character (R.comp N.subtype) =
      Representation.character (S.comp N.subtype) := by
    change χ.realization.character ∘ N.subtype = ψ.realization.character ∘ N.subtype
    simpa only [Irr.realization_character] using hr
  have hHom : ∃ f : VirtualMultiplicity.Space N R S, f ≠ 0 := by
    apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      (R.comp N.subtype) (S.comp N.subtype)).mp
    rw [← hc]
    apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      (R.comp N.subtype) (R.comp N.subtype)).mpr
    refine ⟨1, ?_⟩
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin χ.realization.dimension → ℂ)
    apply hv
    exact congrArg (fun f : IntertwiningMap (R.comp N.subtype) (R.comp N.subtype) => f v) hz
  obtain ⟨ell, ⟨E⟩⟩ := CyclicQuotientHomTwistR5.exists_quotient_twist_equiv N R S hHom
  refine ⟨ell, ?_⟩
  apply Irr.ext
  intro g
  have he := congrFun (Representation.char_iso E) g
  change χ.twist (ell.comp (QuotientGroup.mk' N)) g = ψ.realization.character g at he
  rw [Irr.realization_character] at he
  exact he.symm

theorem packets_eq_iff_quotient_twist :
    {θ : Irr N | Irr.LiesAbove N.subtype θ χ} =
      {θ : Irr N | Irr.LiesAbove N.subtype θ ψ} ↔
      ∃ ell : G ⧸ N →* ℂˣ, ψ = χ.twist (ell.comp (QuotientGroup.mk' N)) := by
  constructor
  · intro hp
    exact exists_quotient_twist_of_restriction_eq N χ ψ
      (restriction_eq_of_packets_eq N χ ψ hp)
  · rintro ⟨ell, rfl⟩
    exact (CharacterTwistRestrictionR3.constituents_eq (QuotientGroup.mk' N) N.subtype
      (fun n => (QuotientGroup.eq_one_iff _).mpr n.property) ell χ).symm

end Feit.CyclicRestrictionPacketsR5
