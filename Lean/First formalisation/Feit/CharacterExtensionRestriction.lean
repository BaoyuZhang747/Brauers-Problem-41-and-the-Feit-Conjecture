import Feit.CyclicExtensionTorsor
import Feit.CharacterTransport
import Feit.ExtensionGaloisActions

/-!
# Restricting actual ordinary extension characters

The restriction to an intermediate subgroup remains irreducible because its
normal restriction is the prescribed irreducible character. Quotient twists
and coefficient automorphisms commute with this literal trace restriction.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (θ : Irr N) (B : Subgroup A) (hNB : N ≤ B)

/-- The original normal character on its actual copy inside B. -/
def normalCharacter : Irr (N.subgroupOf B) :=
  Irr.ofOrdinary (θ.realization.pullbackOfEquiv (Subgroup.subgroupOfEquivOfLe hNB))

@[simp] theorem normalCharacter_apply (n : N.subgroupOf B) :
    normalCharacter N θ B hNB n = θ (Subgroup.subgroupOfEquivOfLe hNB n) := by
  exact congrFun θ.realization_character (Subgroup.subgroupOfEquivOfLe hNB n)

@[simp] theorem normalCharacter_field : (normalCharacter N θ B hNB).field = θ.field := by
  change characterField (fun n => θ.realization.character (Subgroup.subgroupOfEquivOfLe hNB n)) = _
  rw [θ.realization_character]
  exact characterField_comp_eq_of_surjective (θ : N → ℂ)
    (Subgroup.subgroupOfEquivOfLe hNB) (Subgroup.subgroupOfEquivOfLe hNB).surjective

include hNB in
/-- The literal representation restricted to B is irreducible. -/
theorem intermediate_irreducible (X : CharacterExtensions N θ) :
    Representation.IsIrreducible (X.val.realization.representation.comp B.subtype) := by
  let R := X.val.realization.representation
  let e := Subgroup.subgroupOfEquivOfLe hNB
  letI : Nonempty (Fin X.val.realization.dimension) :=
    ⟨⟨0, X.val.realization.degree_pos⟩⟩
  letI : Representation.IsIrreducible (R.comp N.subtype) :=
    realization_restriction_irreducible N θ X
  letI : Representation.IsIrreducible
      ((R.comp B.subtype).comp (N.subgroupOf B).subtype) := by
    change Representation.IsIrreducible ((R.comp N.subtype).comp e.toMonoidHom)
    exact (isIrreducible_comp_iff_of_surjective _ _ e.surjective).mpr inferInstance
  exact CyclicIrreducibleExtension.irreducible_of_restriction (N.subgroupOf B) (R.comp B.subtype)

/-- Same-coordinate restriction, with its derived irreducibility proof. -/
def ordinaryRestriction (X : CharacterExtensions N θ) : OrdinaryIrreducibleCharacter B where
  dimension := X.val.realization.dimension
  representation := X.val.realization.representation.comp B.subtype
  irreducible := intermediate_irreducible N θ B hNB X

/-- Restriction of an actual trace-function extension to an intermediate subgroup. -/
def restriction (X : CharacterExtensions N θ) :
    CharacterExtensions (N.subgroupOf B) (normalCharacter N θ B hNB) :=
  ⟨Irr.ofOrdinary (ordinaryRestriction N θ B hNB X), fun n => by
    change X.val.realization.character ((n : B) : A) = _
    rw [Irr.realization_character, normalCharacter_apply]
    exact X.property (Subgroup.subgroupOfEquivOfLe hNB n)⟩

@[simp] theorem restriction_apply (X : CharacterExtensions N θ) (b : B) :
    restriction N θ B hNB X b = X (b : A) :=
  congrFun X.val.realization_character (b : A)

/-- The actual injection of the intermediate quotient into A/N. -/
def quotientInclusion : B ⧸ N.subgroupOf B →* A ⧸ N :=
  QuotientGroup.map (N.subgroupOf B) N B.subtype le_rfl

@[simp] theorem quotientInclusion_mk (b : B) :
    quotientInclusion N B (QuotientGroup.mk' (N.subgroupOf B) b) =
      QuotientGroup.mk' N (b : A) := rfl

theorem restriction_smul (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ) :
    restriction N θ B hNB (ℓ • X) =
      ℓ.comp (quotientInclusion N B) • restriction N θ B hNB X := by
  apply ext
  intro b
  simp only [restriction_apply, smul_apply, MonoidHom.comp_apply, quotientInclusion_mk]

theorem restriction_difference (X Y : CharacterExtensions N θ) :
    difference (N.subgroupOf B) (normalCharacter N θ B hNB)
      (restriction N θ B hNB X) (restriction N θ B hNB Y) =
      (difference N θ X Y).comp (quotientInclusion N B) := by
  have h := congrArg (restriction N θ B hNB) (difference_smul N θ X Y)
  rw [restriction_smul] at h
  exact ((Classical.choose_spec (existsUnique_twist (N.subgroupOf B)
    (normalCharacter N θ B hNB) (restriction N θ B hNB Y)
      (restriction N θ B hNB X))).2 _ h).symm

@[simp] theorem restriction_closureValue_intermediate (X : CharacterExtensions N θ) (b : B) :
    (restriction N θ B hNB X).val.closureValue b = X.val.closureValue (b : A) := by
  apply Subtype.ext
  simp only [Irr.closureValue_coe, restriction_apply]

/-- Coefficient conjugation commutes with the genuine irreducible restriction. -/
theorem restriction_galois (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ) (X : CharacterExtensions N θ) :
    restriction N θ B hNB (galois N θ hA σ hσ X) =
      galois (N.subgroupOf B) (normalCharacter N θ B hNB) hB σ
        (by rwa [normalCharacter_field]) (restriction N θ B hNB X) := by
  apply ext
  intro b
  simp only [restriction_apply, galois_apply, restriction_closureValue_intermediate]

end Feit.CharacterExtensions
