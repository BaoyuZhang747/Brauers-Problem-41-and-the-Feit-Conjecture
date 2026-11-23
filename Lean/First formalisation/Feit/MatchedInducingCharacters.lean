import Feit.NormalBaseConjugation
import Feit.CyclotomicRealisationOfTrace

/-!
# Prescribed inducing characters from the literal matched tensor pair

The supplied ordinary characters are identified with the actual coefficient
tensors by their traces. Their cyclotomic realizations are constructed from
those matrices. The lower character is transported to the actual subgroup
inside the product ambient group.
-/

noncomputable section
namespace Feit.MatchedInducingCharacters

open Feit.MatchedTensorSystems Feit.MatchedTensorFixedness Feit.ProjectiveCochains
open Feit.AssociatedProjective Feit.ProjectiveTensor Feit.MatchedTensorCompositum
open Feit.NormalBaseConjugation

variable {G Ω : Type} [Group G] [Finite G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c)

local notation "D₀" => MatchedPullbackData.data P e c hc
local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "Uₐ" => Subgroup.map V.subtype (MatchedPullbackData.lowerSubgroup P c)
local notation "D" => (Uₐ ⊔ Z : Subgroup G)
local notation "Uᴰ" => Subgroup.subgroupOf Uₐ D
local notation "R" => MatchedPullbackData.upperScalarRepresentation P e c hc
local notation "L" => MatchedPullbackData.lowerScalarRepresentation P e c hc

def ambientLowerCharacter (ψ : OrdinaryIrreducibleCharacter U) :
    OrdinaryIrreducibleCharacter Uₐ :=
  ψ.pullbackOfEquiv ((U).equivMapOfInjective V.subtype Subtype.val_injective).symm

def productLowerCharacter (ψ : OrdinaryIrreducibleCharacter U) :
    OrdinaryIrreducibleCharacter Uᴰ :=
  NormalBase.characterInSubgroup Uₐ D le_sup_left (ambientLowerCharacter V P c ψ)

omit [Finite G] [V.Normal] [Z.Normal] in
@[simp] theorem productLowerCharacter_apply (ψ : OrdinaryIrreducibleCharacter U) (u : Uᴰ) :
    (productLowerCharacter V Z P c ψ).character u =
      ψ.character (subgroupInProductEquiv V U Z u) := rfl

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (B : V ⧸ N' → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))
  (hupper : Representation.IsIrreducible (upperRepresentation P e c hc B hB))
  (hlower : Representation.IsIrreducible (lowerRepresentation P e c hc B hB))
  (χ : OrdinaryIrreducibleCharacter V)
  (ψ : OrdinaryIrreducibleCharacter (MatchedPullbackData.lowerSubgroup P c))
  (hχ : χ.character = (upperRepresentation P e c hc B hB).character)
  (hψ : ψ.character = (lowerRepresentation P e c hc B hB).character)

def upperRealisation : CyclotomicCharacterRealisation χ := by
  letI := MatchedTensorNormal.upper_dimension_nonempty P
  apply CyclotomicCharacterRealisation.ofTrace χ (upperTensor D₀ R B hB)
  intro v
  rw [hχ, upperTensor, tensorRepresentationOfUnits_character]
  exact (mappedTensorRepresentation_character (ι := Fin P.upperDimension) (κ := κ)
    closureInclusion
    (fun v w => factor P e c hc (QuotientGroup.mk' N' v) (QuotientGroup.mk' N' w))
    ((R).projective D₀) (fun v => B (QuotientGroup.mk' N' v)) ((R).hasMatrixFactor D₀)
    (matrixFactor_comap (QuotientGroup.mk' N') _ _ hB) v).symm

def lowerRealisation : CyclotomicCharacterRealisation ψ := by
  letI := MatchedTensorNormal.upper_dimension_nonempty P
  apply CyclotomicCharacterRealisation.ofTrace ψ (lowerTensor D₀ R L B hB)
  intro v
  rw [hψ, lowerTensor_character_formula]
  exact (mappedTensorRepresentation_character (ι := Fin P.lowerDimension) (κ := κ)
    closureInclusion
    (fun v w => factor P e c hc (lowerQuotient (N' := N') P c v)
      (lowerQuotient (N' := N') P c w))
    ((L).projective D₀ R) (fun v => B (lowerQuotient (N' := N') P c v))
    ((L).hasMatrixFactor D₀ R)
    (matrixFactor_comap (lowerQuotient (N' := N') P c) _ _ hB) v).symm

def inducingCharacters :
    NormalBaseCompositum.InducingCharacters (upperSystem P e c hc B hB hupper)
      (lowerProductSystem V Z P e c hc B hB hlower) where
  upper := χ
  lower := productLowerCharacter V Z P c ψ
  normal := lowerCharacter P e c hc
  upper_realisation := upperRealisation V P e c hc B hB χ hχ
  lower_realisation := by
    let Rψ := lowerRealisation V P e c hc B hB ψ hψ
    exact CyclotomicCharacterRealisation.pullbackEquiv
      (Rψ.pullbackEquiv ((U).equivMapOfInjective V.subtype Subtype.val_injective).symm)
      (Subgroup.subgroupOfEquivOfLe le_sup_left)
  upper_affords v := (congrFun hχ v).trans (mappedTensorRepresentation_character _ _ _ _ _ _ v)
  lower_affords u := (congrFun hψ (subgroupInProductEquiv V U Z u)).trans
    (mappedTensorRepresentation_character _ _ _ _ _ _ (subgroupInProductEquiv V U Z u))
  normal_affords m := congrFun (MatchedTensorNormal.lowerNormalForLift_character P D₀ _) m

omit [V.Normal] [Z.Normal] in
theorem inducingCharacters_normal_field :
    (inducingCharacters V Z P e c hc B hB hupper hlower χ ψ hχ hψ).normal.field = P.alpha.field :=
  lowerCharacter_field P e c hc

/-- The original matched pair supplies the coefficient returns for this
prescribed-character packet, after the explicit lower group identification. -/
def coefficientReturn (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure P.alpha.field σ) :
    PairedReturn (upperSystem P e c hc B hB hupper)
      (lowerProductSystem V Z P e c hc B hB hlower) σ.toRingEquiv :=
  (pairedReturn P e c hc B hB hupper hlower σ hσ).pullbackLower
    (subgroupInProductEquiv V U Z)

end Feit.MatchedInducingCharacters
