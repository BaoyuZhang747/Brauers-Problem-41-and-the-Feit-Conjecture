import Feit.MatchedTensorSystems
import Feit.OrdinaryCoordinates
import Feit.TensorCoordinates

/-!
# Actual ordinary tensor characters of a matched pair

For a literal inverse-factor projective parameter whose complex matrices are
irreducible, both associated tensor representations are proved irreducible.
They yield actual ordinary characters with the field-compositum and normalized
centralizer conclusions. No tensor irreducibility, fixedness or field conclusion
is assumed. The all-character bijection and its simultaneous restriction to
every intermediate subgroup are separate endpoint integrations.
-/

noncomputable section
namespace Feit.MatchedTensorCharacters

open Feit.MatchedTensorSystems Feit.MatchedTensorFixedness Feit.MatchedTensorCompositum
open Feit.ProjectiveCochains Feit.TensorCoordinates

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c)

local notation "D" => MatchedPullbackData.data P e c hc
local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "R" => MatchedPullbackData.upperScalarRepresentation P e c hc
local notation "S" => MatchedPullbackData.lowerScalarRepresentation P e c hc

local instance upperNonempty : Nonempty (Fin P.upperDimension) :=
  MatchedTensorNormal.upper_dimension_nonempty P

local instance lowerNonempty : Nonempty (Fin P.lowerDimension) :=
  MatchedTensorNormal.lower_dimension_nonempty P

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (B : V ⧸ N' → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))

/-- Literal projective irreducibility after the actual coefficient inclusion. -/
abbrev ParameterIrreducible : Prop :=
  IsProjectivelyIrreducible (matrixOperators (fun q => matrixUnitMap closureInclusion (B q)))

include B in
omit [Finite V] [Finite Ω] [N.Normal] [N'.Normal] in
theorem parameter_nonempty (hirr : ParameterIrreducible B) : Nonempty κ := by
  classical
  let : Nontrivial (κ → ℂ) := hirr.1
  by_contra h
  have : IsEmpty κ := not_nonempty_iff.mp h
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (κ → ℂ)
  exact hfg (Subsingleton.elim f g)

theorem upper_irreducible (hirr : ParameterIrreducible B) :
    Representation.IsIrreducible (upperRepresentation P e c hc B hB) := by
  let ρ := MatchedTensorNormal.upperNormalForLift P D
    (MatchedPullbackData.data_embed_range P e c hc)
  let : Representation.IsIrreducible ρ :=
    MatchedTensorNormal.upperNormalForLift_irreducible P D _
  exact mappedTensorRepresentation_irreducible closureInclusion ρ
    (QuotientGroup.mk' N') (QuotientGroup.mk'_surjective N') N'.subtype
    (factor P e c hc) ((R).projective D) B ((R).hasMatrixFactor D) hB
    (MatchedTensorNormal.associated_upper_normal_matrix P D _)
    (fun n => (QuotientGroup.eq_one_iff (n : V)).mpr n.property)
    (parameter_one P e c hc B hB) hirr

theorem lower_irreducible (hirr : ParameterIrreducible B) :
    Representation.IsIrreducible (lowerRepresentation P e c hc B hB) := by
  let ρ := MatchedTensorNormal.lowerNormalForLift P D
    (MatchedPullbackData.data_embed_range P e c hc)
  let : Representation.IsIrreducible ρ :=
    MatchedTensorNormal.lowerNormalForLift_irreducible P D _
  exact mappedTensorRepresentation_irreducible closureInclusion ρ
    (lowerQuotient (N' := N') P c) (lowerQuotient_surjective P e c hc)
    (MatchedTensorNormal.lowerNormalInclusion N' U)
    (factor P e c hc) ((S).projective D R) B ((S).hasMatrixFactor D R) hB
    (MatchedTensorNormal.associated_lower_normal_matrix P D _)
    (fun n => (QuotientGroup.eq_one_iff (n : V)).mpr n.property.1)
    (parameter_one P e c hc B hB) hirr

/-- The upper ordinary character is constructed from the proved irreducible tensor. -/
def upperCharacter (hirr : ParameterIrreducible B) : OrdinaryIrreducibleCharacter V :=
  OrdinaryIrreducibleCharacter.ofRepresentation (upperRepresentation P e c hc B hB)
    (upper_irreducible P e c hc B hB hirr)

/-- The lower ordinary character is constructed from the same actual parameter. -/
def lowerTensorCharacter (hirr : ParameterIrreducible B) : OrdinaryIrreducibleCharacter U :=
  OrdinaryIrreducibleCharacter.ofRepresentation (lowerRepresentation P e c hc B hB)
    (lower_irreducible P e c hc B hB hirr)

@[simp] theorem upperCharacter_affords (hirr : ParameterIrreducible B) :
    (upperCharacter P e c hc B hB hirr).character =
      (upperRepresentation P e c hc B hB).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

@[simp] theorem lowerTensorCharacter_affords (hirr : ParameterIrreducible B) :
    (lowerTensorCharacter P e c hc B hB hirr).character =
      (lowerRepresentation P e c hc B hB).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

/-- The field identity is a consequence for the constructed actual characters. -/
theorem tensor_character_field_compositum (hirr : ParameterIrreducible B) :
    (lowerTensorCharacter P e c hc B hB hirr).field =
      P.alpha.field ⊔ (upperCharacter P e c hc B hB hirr).field := by
  let : Nonempty κ := parameter_nonempty B hirr
  exact field_compositum P e c hc B hB (upper_irreducible P e c hc B hB hirr)
    (lower_irreducible P e c hc B hB hirr) _ _
    (upperCharacter_affords P e c hc B hB hirr)
    (lowerTensorCharacter_affords P e c hc B hB hirr)

theorem tensor_character_normalized_centralizer (hirr : ParameterIrreducible B)
    (u : U) (hu : (u : V) ∈ Subgroup.centralizer (N' : Set V)) :
    (upperCharacter P e c hc B hB hirr).character (u : V) /
        (upperCharacter P e c hc B hB hirr).character 1 =
      (lowerTensorCharacter P e c hc B hB hirr).character u /
        (lowerTensorCharacter P e c hc B hB hirr).character 1 :=
  normalized_centralizer_values P e c hc B hB _ _
    (upperCharacter_affords P e c hc B hB hirr)
    (lowerTensorCharacter_affords P e c hc B hB hirr) u hu

/-- Source-shaped tensor-character endpoint for a given irreducible inverse-factor
parameter. The group, characters and all three stated conclusions are constructed. -/
theorem exists_tensor_character_pair (hirr : ParameterIrreducible B) :
    U < ⊤ ∧ ∃ χ : OrdinaryIrreducibleCharacter V, ∃ ψ : OrdinaryIrreducibleCharacter U,
      χ.character = (upperRepresentation P e c hc B hB).character ∧
      ψ.character = (lowerRepresentation P e c hc B hB).character ∧
      ψ.field = P.alpha.field ⊔ χ.field ∧
      ∀ u : U, (u : V) ∈ Subgroup.centralizer (N' : Set V) →
        χ.character (u : V) / χ.character 1 = ψ.character u / ψ.character 1 :=
  ⟨MatchedPullbackData.lowerSubgroup_lt_top P e c hc,
    upperCharacter P e c hc B hB hirr, lowerTensorCharacter P e c hc B hB hirr,
    upperCharacter_affords P e c hc B hB hirr,
    lowerTensorCharacter_affords P e c hc B hB hirr,
    tensor_character_field_compositum P e c hc B hB hirr,
    tensor_character_normalized_centralizer P e c hc B hB hirr⟩

end Feit.MatchedTensorCharacters
