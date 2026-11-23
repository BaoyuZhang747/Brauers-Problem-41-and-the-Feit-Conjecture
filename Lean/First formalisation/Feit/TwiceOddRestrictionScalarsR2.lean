import Feit.OrdinaryVirtualExpansionR2
import Feit.FaithfulOrderTwoCentralCharacterR2
import Mathlib.GroupTheory.Abelianization.Defs

/-! Actual constituents inherit scalar operators through their nonzero
intertwiners. A minus-one scalar on a derived-subgroup element excludes
degree one. The source restriction and its natural multiplicities are
constructed from the original ordinary representation. -/

noncomputable section
namespace Feit.TwiceOddRestrictionScalarsR2
open OrdinaryVirtualExpansionR2

variable {P V : Type} [Group P] [Finite P] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (R : Representation ℂ P V)

def multiplicity (τ : Irr P) : ℕ := ((character R) τ).toNat

theorem multiplicity_eq_hom_finrank (τ : Irr P) : multiplicity R τ =
    Module.finrank ℂ (Representation.IntertwiningMap τ.realization.representation R) := by
  rw [multiplicity, coefficient_eq_hom_finrank, Int.toNat_natCast]

theorem coefficient_eq_nat_multiplicity (τ : Irr P) :
    (character R) τ = (multiplicity R τ : ℤ) :=
  (Int.toNat_of_nonneg (coefficient_nonnegative R τ)).symm

theorem exists_constituent_intertwiner (τ : Irr P) (hτ : (character R) τ ≠ 0) :
    ∃ f : Representation.IntertwiningMap τ.realization.representation R, f ≠ 0 := by
  apply (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
  rw [coefficient_eq_hom_finrank] at hτ
  exact Nat.pos_of_ne_zero (fun h => hτ (by rw [h, Nat.cast_zero]))

theorem constituent_scalar (τ : Irr P) (hτ : (character R) τ ≠ 0)
    (z : P) (a : ℂ) (hz : R z = a • (1 : Module.End ℂ V)) :
    τ.realization.representation z = a •
      (1 : Module.End ℂ (Fin τ.realization.dimension → ℂ)) := by
  let : Representation.IsIrreducible τ.realization.representation := τ.realization.irreducible
  obtain ⟨f, hf⟩ := exists_constituent_intertwiner R τ hτ
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  apply LinearMap.ext
  intro x
  apply hinj
  rw [f.isIntertwining, hz]
  simp

theorem constituent_scalar_value (τ : Irr P) (hτ : (character R) τ ≠ 0)
    (z : P) (a : ℂ) (hz : R z = a • (1 : Module.End ℂ V)) :
    τ z = a * (τ.degree : ℂ) := by
  have ht := congrArg (LinearMap.trace ℂ (Fin τ.realization.dimension → ℂ))
    (constituent_scalar R τ hτ z a hz)
  change τ.realization.character z = _ at ht
  rw [Irr.realization_character] at ht
  simpa [Irr.degree, OrdinaryIrreducibleCharacter.degree] using ht

theorem constituent_nonlinear (τ : Irr P) (hτ : (character R) τ ≠ 0)
    (z : P) (hz : R z = (-1 : ℂ) • (1 : Module.End ℂ V))
    (hderived : z ∈ commutator P) : τ.degree ≠ 1 := by
  intro hdegree
  have hsign := constituent_scalar_value R τ hτ z (-1) hz
  have hd : τ.realization.determinantCharacter z = 1 :=
    Abelianization.commutator_subset_ker τ.realization.determinantCharacter hderived
  have hlin : τ z = 1 := by
    rw [← Irr.realization_character,
      τ.realization.character_eq_determinant_of_degree_one hdegree, hd]
    rfl
  rw [hlin, hdegree] at hsign
  norm_num at hsign

section Source
variable {G : Type} [Group G] [Finite G] (S : Subgroup G) (ρ : Irr G)

def restriction : Representation ℂ S (Fin ρ.realization.dimension → ℂ) :=
  ρ.realization.representation.comp S.subtype

def restrictionVirtual : VirtualCharacter S := character (restriction S ρ)

theorem restrictionVirtual_values (s : S) :
    VirtualCharacter.character (restrictionVirtual S ρ) s = ρ s.val := by
  rw [restrictionVirtual, character_values]
  exact congrFun ρ.realization_character s.val

theorem faithful_restriction_sign
    (hfaithful : Function.Injective ρ.realization.representation)
    (hcenter : Nat.card (Subgroup.center G) = 2)
    (z : Subgroup.center G) (hz : z ≠ 1) (hzS : z.val ∈ S) :
    restriction S ρ ⟨z.val, hzS⟩ = (-1 : ℂ) •
      (1 : Module.End ℂ (Fin ρ.realization.dimension → ℂ)) := by
  change ρ.realization.representation z.val = _
  rw [FaithfulOrderTwoCentralCharacterR2.representation_center ρ.realization z,
    FaithfulOrderTwoCentralCharacterR2.character_value_of_ne_one
      ρ.realization hfaithful hcenter z hz]

theorem faithful_restriction_constituent_nonlinear
    (hfaithful : Function.Injective ρ.realization.representation)
    (hcenter : Nat.card (Subgroup.center G) = 2)
    (z : Subgroup.center G) (hz : z ≠ 1) (hzS : z.val ∈ S)
    (hderived : (⟨z.val, hzS⟩ : S) ∈ commutator S)
    (τ : Irr S) (hτ : restrictionVirtual S ρ τ ≠ 0) : τ.degree ≠ 1 :=
  constituent_nonlinear (restriction S ρ) τ hτ ⟨z.val, hzS⟩
    (faithful_restriction_sign S ρ hfaithful hcenter z hz hzS) hderived

end Source
end Feit.TwiceOddRestrictionScalarsR2
