import Feit.VirtualMultiplicityTwist
import Feit.VirtualMultiplicityNaturality
import Feit.VirtualMultiplicityCharacter

/-!
# Naturality and inverse twists on the integral multiplicity lattice

All maps here are the actual quotient Hom construction. Character injectivity
promotes the checked operator identities to integral virtual character identities.
-/

noncomputable section
namespace Feit.VirtualMultiplicity

variable {G V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (N : Subgroup G) [N.Normal]
  {R : Representation ℂ G V} {S : Representation ℂ G W}
  [Representation.IsIrreducible (R.comp N.subtype)]
  [Representation.IsIrreducible (S.comp N.subtype)]

theorem characterMap_congr (e : Representation.Equiv R S) (β : VirtualCharacter G) :
    characterMap N R β = characterMap N S β := by
  apply VirtualCharacter.character_injective
  funext q
  rw [characterMap_character, characterMap_character]
  apply Finsupp.sum_congr
  intro χ _
  rw [character_congr N e (Representation.Equiv.refl χ.realization.representation)]

variable (R) (ℓ : G ⧸ N →* ℂˣ)

omit [Finite G] [FiniteDimensional ℂ V]
  [Representation.IsIrreducible (R.comp N.subtype)] in
theorem twistExtension_restrict :
    (twistExtension N R ℓ).comp N.subtype = R.comp N.subtype := by
  ext n v
  have hn : QuotientGroup.mk' N (n : G) = 1 :=
    (QuotientGroup.eq_one_iff (n : G)).mpr n.property
  change (ℓ (QuotientGroup.mk' N (n : G)) : ℂ) • R n v = R n v
  rw [hn, map_one, Units.val_one, one_smul]

theorem twistExtension_normal_irreducible :
    Representation.IsIrreducible ((twistExtension N R ℓ).comp N.subtype) := by
  rw [twistExtension_restrict]
  infer_instance

attribute [local instance] twistExtension_normal_irreducible

/-- Twisting the chosen genuine extension twists virtual multiplicity inversely. -/
theorem characterMap_twistExtension (β : VirtualCharacter G) :
    characterMap N (twistExtension N R ℓ) β =
      VirtualCharacter.twist (characterMap N R β) ℓ⁻¹ := by
  apply VirtualCharacter.character_injective
  funext q
  rw [characterMap_character, VirtualCharacter.character_twist, characterMap_character]
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro χ _
  rw [character_twistExtension]
  ring

end Feit.VirtualMultiplicity
