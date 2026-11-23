import Feit.MatchedPullbackData
import Feit.MatchedTensorNormal
import Feit.MatchedTensorCompositum
import Feit.CommonLiftReturns
import Feit.AssociatedTensorTraces

/-!
# Literal tensor systems of an actual cyclotomic matched pair

These constructions assemble the actual pullback groups, associated matrices,
normal irreducibility and common coefficient returns. The intermediate packet
constructors keep full tensor irreducibility explicit; its proof from an
irreducible projective parameter is supplied by the separate Clifford bridge.
No field or fixedness conclusion is an input.
-/

noncomputable section
namespace Feit.MatchedTensorSystems

open Feit.ProjectiveCochains Feit.MatchedTensorFixedness Feit.MatchedTensorCompositum
open Feit.AssociatedProjective
open Feit.ProjectiveTensor
open scoped Kronecker

/-- A named trace formula avoids expanding the entire constructed common lift
when comparing the lower tensor with its scalar extension. -/
theorem lowerTensor_character_formula
    {V₀ Ω₀ K ι ν κ : Type*} [Group V₀] [Group Ω₀] [Field K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
    {N₀ U₀ : Subgroup V₀} [N₀.Normal] {H₀ : Subgroup Ω₀}
    (D₀ : CommonLift.Data N₀ U₀ H₀)
    (R₀ : ScalarRepresentation (K := K) (ι := ι) D₀)
    (S₀ : LowerScalarRepresentation (κ := ν) D₀ R₀)
    (B₀ : V₀ ⧸ N₀ → (Matrix κ κ K)ˣ)
    (hB₀ : HasMatrixFactor (fun q r => (R₀.factor D₀ q r)⁻¹)
      (fun q => (B₀ q : Matrix κ κ K))) (v : U₀) :
    (lowerTensor D₀ R₀ S₀ B₀ hB₀).character v =
      Matrix.trace (S₀.projective D₀ R₀ v : Matrix ν ν K) *
        Matrix.trace (B₀ (QuotientGroup.mk' N₀ (v : V₀)) : Matrix κ κ K) := by
  change LinearMap.trace K _ (Matrix.toLin'
    ((S₀.projective D₀ R₀ v : Matrix ν ν K) ⊗ₖ
      (B₀ (QuotientGroup.mk' N₀ (v : V₀)) : Matrix κ κ K))) = _
  rw [Matrix.trace_toLin'_eq, Matrix.trace_kronecker]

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

abbrev factor : V ⧸ N' → V ⧸ N' → cyclotomicClosureˣ := (R).factor D

def lowerQuotient : U →* V ⧸ N' := (QuotientGroup.mk' N').comp (U).subtype

include e hc in
omit [Finite V] in
theorem lowerQuotient_surjective : Function.Surjective (lowerQuotient (N' := N') P c) :=
  CommonLift.exists_representative N' U (D).cover

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (B : V ⧸ N' → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))

include hB in
omit [Finite V] in
theorem parameter_one : B 1 = 1 :=
  unit_matrix_one_of_normalized_inverse_factor _ B hB ((R).factor_isNormalized D)

def upperRepresentation : Representation ℂ V ((Fin P.upperDimension × κ) → ℂ) :=
  mappedTensorRepresentation closureInclusion
    (fun v w => factor P e c hc (QuotientGroup.mk' N' v) (QuotientGroup.mk' N' w))
    ((R).projective D) (fun v => B (QuotientGroup.mk' N' v)) ((R).hasMatrixFactor D)
    (matrixFactor_comap (QuotientGroup.mk' N') _ _ hB)

def lowerRepresentation : Representation ℂ U ((Fin P.lowerDimension × κ) → ℂ) :=
  mappedTensorRepresentation closureInclusion
    (fun v w => factor P e c hc (lowerQuotient (N' := N') P c v) (lowerQuotient (N' := N') P c w))
    ((S).projective D R) (fun v => B (lowerQuotient (N' := N') P c v)) ((S).hasMatrixFactor D R)
    (matrixFactor_comap (lowerQuotient (N' := N') P c) _ _ hB)

/-- Actual upper packet. The normal irreducibility and restriction are proved,
while the full tensor irreducibility is the explicit Clifford input here. -/
def upperSystem (hirr : Representation.IsIrreducible (upperRepresentation P e c hc B hB)) :
    QuotientTensorSystem closureInclusion (factor P e c hc) B hB V N' (Fin P.upperDimension) where
  quotient := QuotientGroup.mk' N'
  quotient_surjective := QuotientGroup.mk'_surjective N'
  normalEmbedding := N'.subtype
  quotient_normal n := (QuotientGroup.eq_one_iff (n : V)).mpr n.property
  normalRepresentation := MatchedTensorNormal.upperNormalForLift P D
    (MatchedPullbackData.data_embed_range P e c hc)
  normal_irreducible := MatchedTensorNormal.upperNormalForLift_irreducible P D _
  projective := (R).projective D
  factor := (R).hasMatrixFactor D
  normal_restriction := MatchedTensorNormal.associated_upper_normal_matrix P D _
  tensor_irreducible := hirr

/-- The lower packet uses the same quotient, factor and parameter matrices. -/
def lowerSystem (hirr : Representation.IsIrreducible (lowerRepresentation P e c hc B hB)) :
    QuotientTensorSystem closureInclusion (factor P e c hc) B hB U
      (N' ⊓ U : Subgroup V) (Fin P.lowerDimension) where
  quotient := lowerQuotient (N' := N') P c
  quotient_surjective := lowerQuotient_surjective P e c hc
  normalEmbedding := MatchedTensorNormal.lowerNormalInclusion N' U
  quotient_normal n := (QuotientGroup.eq_one_iff (n : V)).mpr n.property.1
  normalRepresentation := MatchedTensorNormal.lowerNormalForLift P D
    (MatchedPullbackData.data_embed_range P e c hc)
  normal_irreducible := MatchedTensorNormal.lowerNormalForLift_irreducible P D _
  projective := (S).projective D R
  factor := (S).hasMatrixFactor D R
  normal_restriction := MatchedTensorNormal.associated_lower_normal_matrix P D _
  tensor_irreducible := hirr

abbrev lowerCharacter : OrdinaryIrreducibleCharacter (N' ⊓ U : Subgroup V) :=
  MatchedTensorNormal.lowerCharacterForLift P D (MatchedPullbackData.data_embed_range P e c hc)

omit [Finite V] in
theorem lowerCharacter_field : (lowerCharacter P e c hc).field = P.alpha.field :=
  MatchedTensorNormal.lowerCharacterForLift_field P D _

/-- Both packets receive the same quotient cochain and the original matched
return units, pulled back through the constructed common lift. -/
def pairedReturn
    (hupper : Representation.IsIrreducible (upperRepresentation P e c hc B hB))
    (hlower : Representation.IsIrreducible (lowerRepresentation P e c hc B hB))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure P.alpha.field σ) :
    PairedReturn (upperSystem P e c hc B hB hupper)
      (lowerSystem P e c hc B hB hlower) σ.toRingEquiv := by
  let C := P.coefficientReturn σ hσ
  let a : Ω →* cyclotomicClosureˣ := C.returnCharacter.comp (QuotientGroup.mk' N)
  have ha : ∀ n : N', a ((D).embed n) = 1 := by
    intro n
    apply C.return_trivial_on_normal ⟨(D).embed n,
      (MatchedPullbackData.data_embed_range P e c hc).le ⟨n, rfl⟩⟩
  exact {
    cochain := CommonLiftReturns.returnCochain D a
    cochain_one := CommonLiftReturns.returnCochain_one D a
    upperConjugator := C.upperConjugator
    lowerConjugator := C.lowerConjugator
    upper_return := CommonLiftReturns.upper_coefficient_return D a ha σ.toRingEquiv
      P.upperMatrixUnits C.upperConjugator C.upper_hasCoefficientReturn
    lower_return := CommonLiftReturns.lower_coefficient_return D a ha σ.toRingEquiv
      P.lowerMatrixUnits C.lowerConjugator C.lower_hasCoefficientReturn }

/-- The field endpoint for actual tensor characters. No field containment or
fixedness premise occurs; the two full tensor irreducibility proofs are visible. -/
theorem field_compositum [Nonempty κ]
    (hupper : Representation.IsIrreducible (upperRepresentation P e c hc B hB))
    (hlower : Representation.IsIrreducible (lowerRepresentation P e c hc B hB))
    (χ : OrdinaryIrreducibleCharacter V) (ψ : OrdinaryIrreducibleCharacter U)
    (hχ : χ.character = (upperRepresentation P e c hc B hB).character)
    (hψ : ψ.character = (lowerRepresentation P e c hc B hB).character) :
    ψ.field = P.alpha.field ⊔ χ.field := by
  rw [← lowerCharacter_field P e c hc]
  apply field_compositum_of_paired_returns (factor P e c hc) B hB
    (parameter_one P e c hc B hB) (upperSystem P e c hc B hB hupper)
    (lowerSystem P e c hc B hB hlower) χ ψ (lowerCharacter P e c hc)
  · intro v
    rw [hχ]
    exact mappedTensorRepresentation_character _ _ _ _ _ _ v
  · intro v
    rw [hψ]
    exact mappedTensorRepresentation_character _ _ _ _ _ _ v
  · intro m
    exact congrFun (MatchedTensorNormal.lowerNormalForLift_character P D _) m
  · intro σ hσ
    rw [lowerCharacter_field P e c hc] at hσ
    exact ⟨pairedReturn P e c hc B hB hupper hlower σ hσ⟩

omit [Finite V] in
/-- Equality of normalized centralizer values for these literal complex tensor
characters follows from the already proved scalar trace calculation. -/
theorem normalized_centralizer_values
    (χ : OrdinaryIrreducibleCharacter V) (ψ : OrdinaryIrreducibleCharacter U)
    (hχ : χ.character = (upperRepresentation P e c hc B hB).character)
    (hψ : ψ.character = (lowerRepresentation P e c hc B hB).character)
    (u : U) (hu : (u : V) ∈ Subgroup.centralizer (N' : Set V)) :
    χ.character (u : V) / χ.character 1 = ψ.character u / ψ.character 1 := by
  have h := normalized_tensor_characters_equal D R S B hB u hu
  have huC : ∀ v, (upperRepresentation P e c hc B hB).character v =
      closureInclusion ((upperTensor D R B hB).character v) := by
    intro v
    rw [upperTensor, ProjectiveTensor.tensorRepresentationOfUnits_character]
    exact mappedTensorRepresentation_character _ _ _ _ _ _ v
  have hlC : ∀ v, (lowerRepresentation P e c hc B hB).character v =
      closureInclusion ((lowerTensor D R S B hB).character v) := by
    intro v
    rw [lowerTensor_character_formula]
    exact mappedTensorRepresentation_character _ _ _ _ _ _ v
  rw [hχ, hψ, huC, huC, hlC, hlC]
  exact (map_div₀ closureInclusion _ _).symm.trans
    ((congrArg closureInclusion h).trans (map_div₀ closureInclusion _ _))

end Feit.MatchedTensorSystems
