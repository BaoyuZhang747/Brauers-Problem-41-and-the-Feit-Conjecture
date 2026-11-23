import Feit.MatchedTensorCharacters
import Feit.AssociatedIntermediate
import Feit.MatchedPullbackIndices

/-!
# Tensor characters at every intermediate subgroup of the fixed matched pair

The upper and lower projective matrices are literal restrictions of the original
pair, with its common factor and return cochain restricted along the actual
quotient inclusion. No common lift is reselected. An arbitrary irreducible
inverse-factor parameter on J/N gives actual irreducible ordinary characters,
the exact index, their field compositum and normalized centralizer equality.
The all-character bijection is a separate assembly step.
-/

noncomputable section
namespace Feit.MatchedIntermediateCharacters

open Feit.ProjectiveCochains Feit.ProjectiveTensor Feit.AssociatedProjective
open Feit.MatchedTensorFixedness Feit.MatchedTensorCompositum Feit.TensorCoordinates

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c) (J : Subgroup V) (hNJ : N' ≤ J)

local notation "D" => MatchedPullbackData.data P e c hc
local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "R" => MatchedPullbackData.upperScalarRepresentation P e c hc
local notation "S" => MatchedPullbackData.lowerScalarRepresentation P e c hc
local notation "UJ" => (J ⊓ U : Subgroup V)
local notation "πJ" => (AssociatedIntermediate.lowerQuotient (N := N') J : (J ⊓ U : Subgroup V) →* J ⧸ N'.subgroupOf J)

local instance upperNonempty : Nonempty (Fin P.upperDimension) :=
  MatchedTensorNormal.upper_dimension_nonempty P
local instance lowerNonempty : Nonempty (Fin P.lowerDimension) :=
  MatchedTensorNormal.lower_dimension_nonempty P

abbrev factor := AssociatedIntermediate.factor D R J
abbrev upperMatrices := AssociatedIntermediate.upper D R J
abbrev lowerMatrices := AssociatedIntermediate.lower D R S J

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (B : J ⧸ N'.subgroupOf J → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (factor P e c hc J q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))

include hB in
omit [Finite V] in
theorem parameter_one : B 1 = 1 :=
  unit_matrix_one_of_normalized_inverse_factor _ B hB
    (AssociatedIntermediate.factor_normalized D R J)

def upperRepresentation : Representation ℂ J ((Fin P.upperDimension × κ) → ℂ) :=
  mappedTensorRepresentation closureInclusion
    (fun v w => factor P e c hc J (QuotientGroup.mk' (N'.subgroupOf J) v)
      (QuotientGroup.mk' (N'.subgroupOf J) w))
    (upperMatrices P e c hc J) (fun v => B (QuotientGroup.mk' (N'.subgroupOf J) v))
    (AssociatedIntermediate.upper_factor D R J)
    (matrixFactor_comap (QuotientGroup.mk' (N'.subgroupOf J)) _ _ hB)

def lowerRepresentation : Representation ℂ UJ ((Fin P.lowerDimension × κ) → ℂ) :=
  mappedTensorRepresentation closureInclusion
    (fun v w => factor P e c hc J (πJ v) (πJ w))
    (lowerMatrices P e c hc J) (fun v => B (πJ v))
    (AssociatedIntermediate.lower_factor D R S J) (matrixFactor_comap πJ _ _ hB)

abbrev ParameterIrreducible : Prop :=
  IsProjectivelyIrreducible (matrixOperators (fun q => matrixUnitMap closureInclusion (B q)))

include hNJ in
theorem upper_irreducible (hirr : ParameterIrreducible J B) :
    Representation.IsIrreducible (upperRepresentation P e c hc J B hB) := by
  let ρ := MatchedTensorNormal.upperNormalForLift P D
    (MatchedPullbackData.data_embed_range P e c hc)
  let : Representation.IsIrreducible ρ := MatchedTensorNormal.upperNormalForLift_irreducible P D _
  exact mappedTensorRepresentation_irreducible closureInclusion ρ
    (QuotientGroup.mk' (N'.subgroupOf J)) (QuotientGroup.mk'_surjective (N'.subgroupOf J))
    (AssociatedIntermediate.normalAt J hNJ) (factor P e c hc J)
    (upperMatrices P e c hc J) B (AssociatedIntermediate.upper_factor D R J) hB
    (MatchedTensorNormal.associated_upper_normal_matrix P D _)
    (AssociatedIntermediate.upper_quotient_normal J hNJ)
    (parameter_one P e c hc J B hB) hirr

include hNJ in
theorem lower_irreducible (hirr : ParameterIrreducible J B) :
    Representation.IsIrreducible (lowerRepresentation P e c hc J B hB) := by
  let ρ := MatchedTensorNormal.lowerNormalForLift P D
    (MatchedPullbackData.data_embed_range P e c hc)
  let : Representation.IsIrreducible ρ := MatchedTensorNormal.lowerNormalForLift_irreducible P D _
  exact mappedTensorRepresentation_irreducible closureInclusion ρ πJ
    (AssociatedIntermediate.lowerQuotient_surjective D J hNJ)
    (AssociatedIntermediate.lowerNormalAt J hNJ) (factor P e c hc J)
    (lowerMatrices P e c hc J) B (AssociatedIntermediate.lower_factor D R S J) hB
    (MatchedTensorNormal.associated_lower_normal_matrix P D _)
    (AssociatedIntermediate.lower_quotient_normal J hNJ)
    (parameter_one P e c hc J B hB) hirr

def upperSystem (hirr : ParameterIrreducible J B) :
    QuotientTensorSystem closureInclusion (factor P e c hc J) B hB J N'
      (Fin P.upperDimension) where
  quotient := QuotientGroup.mk' (N'.subgroupOf J)
  quotient_surjective := QuotientGroup.mk'_surjective (N'.subgroupOf J)
  normalEmbedding := AssociatedIntermediate.normalAt J hNJ
  quotient_normal := AssociatedIntermediate.upper_quotient_normal J hNJ
  normalRepresentation := MatchedTensorNormal.upperNormalForLift P D
    (MatchedPullbackData.data_embed_range P e c hc)
  normal_irreducible := MatchedTensorNormal.upperNormalForLift_irreducible P D _
  projective := upperMatrices P e c hc J
  factor := AssociatedIntermediate.upper_factor D R J
  normal_restriction := MatchedTensorNormal.associated_upper_normal_matrix P D _
  tensor_irreducible := upper_irreducible P e c hc J hNJ B hB hirr

def lowerSystem (hirr : ParameterIrreducible J B) :
    QuotientTensorSystem closureInclusion (factor P e c hc J) B hB UJ
      (N' ⊓ U : Subgroup V) (Fin P.lowerDimension) where
  quotient := πJ
  quotient_surjective := AssociatedIntermediate.lowerQuotient_surjective D J hNJ
  normalEmbedding := AssociatedIntermediate.lowerNormalAt J hNJ
  quotient_normal := AssociatedIntermediate.lower_quotient_normal J hNJ
  normalRepresentation := MatchedTensorNormal.lowerNormalForLift P D
    (MatchedPullbackData.data_embed_range P e c hc)
  normal_irreducible := MatchedTensorNormal.lowerNormalForLift_irreducible P D _
  projective := lowerMatrices P e c hc J
  factor := AssociatedIntermediate.lower_factor D R S J
  normal_restriction := MatchedTensorNormal.associated_lower_normal_matrix P D _
  tensor_irreducible := lower_irreducible P e c hc J hNJ B hB hirr

def pairedReturn (hirr : ParameterIrreducible J B)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure P.alpha.field σ) :
    PairedReturn (upperSystem P e c hc J hNJ B hB hirr)
      (lowerSystem P e c hc J hNJ B hB hirr) σ.toRingEquiv := by
  let C := P.coefficientReturn σ hσ
  let a : Ω →* cyclotomicClosureˣ := C.returnCharacter.comp (QuotientGroup.mk' N)
  have ha : ∀ n : N', a ((D).embed n) = 1 := by
    intro n
    exact C.return_trivial_on_normal ⟨(D).embed n,
      (MatchedPullbackData.data_embed_range P e c hc).le ⟨n, rfl⟩⟩
  let b := CommonLiftReturns.returnCochain D a
  exact {
    cochain := AssociatedIntermediate.cochain J b
    cochain_one := AssociatedIntermediate.cochain_one J b (CommonLiftReturns.returnCochain_one D a)
    upperConjugator := C.upperConjugator
    lowerConjugator := C.lowerConjugator
    upper_return := AssociatedIntermediate.upper_return D R J σ.toRingEquiv b C.upperConjugator
      (CommonLiftReturns.upper_coefficient_return D a ha σ.toRingEquiv
        P.upperMatrixUnits C.upperConjugator C.upper_hasCoefficientReturn)
    lower_return := AssociatedIntermediate.lower_return D R S J σ.toRingEquiv b C.lowerConjugator
      (CommonLiftReturns.lower_coefficient_return D a ha σ.toRingEquiv
        P.lowerMatrixUnits C.lowerConjugator C.lower_hasCoefficientReturn) }

def upperCharacter (hirr : ParameterIrreducible J B) : OrdinaryIrreducibleCharacter J :=
  OrdinaryIrreducibleCharacter.ofRepresentation (upperRepresentation P e c hc J B hB)
    (upper_irreducible P e c hc J hNJ B hB hirr)

def lowerCharacter (hirr : ParameterIrreducible J B) : OrdinaryIrreducibleCharacter UJ :=
  OrdinaryIrreducibleCharacter.ofRepresentation (lowerRepresentation P e c hc J B hB)
    (lower_irreducible P e c hc J hNJ B hB hirr)

@[simp] theorem upperCharacter_affords (hirr : ParameterIrreducible J B) :
    (upperCharacter P e c hc J hNJ B hB hirr).character =
      (upperRepresentation P e c hc J B hB).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

@[simp] theorem lowerCharacter_affords (hirr : ParameterIrreducible J B) :
    (lowerCharacter P e c hc J hNJ B hB hirr).character =
      (lowerRepresentation P e c hc J B hB).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

theorem field_compositum (hirr : ParameterIrreducible J B) :
    (lowerCharacter P e c hc J hNJ B hB hirr).field =
      P.alpha.field ⊔ (upperCharacter P e c hc J hNJ B hB hirr).field := by
  let : Nonempty κ := MatchedTensorCharacters.parameter_nonempty B hirr
  rw [← MatchedTensorSystems.lowerCharacter_field P e c hc]
  apply field_compositum_of_paired_returns (factor P e c hc J) B hB
    (parameter_one P e c hc J B hB) (upperSystem P e c hc J hNJ B hB hirr)
    (lowerSystem P e c hc J hNJ B hB hirr) _ _ (MatchedTensorSystems.lowerCharacter P e c hc)
  · intro j
    rw [upperCharacter_affords]
    exact mappedTensorRepresentation_character _ _ _ _ _ _ j
  · intro j
    rw [lowerCharacter_affords]
    exact mappedTensorRepresentation_character _ _ _ _ _ _ j
  · intro m
    exact congrFun (MatchedTensorNormal.lowerNormalForLift_character P D _) m
  · intro σ hσ
    rw [MatchedTensorSystems.lowerCharacter_field P e c hc] at hσ
    exact ⟨pairedReturn P e c hc J hNJ B hB hirr σ hσ⟩

theorem normalized_centralizer (hirr : ParameterIrreducible J B)
    (v : UJ) (hv : (v : V) ∈ Subgroup.centralizer (N' : Set V)) :
    (upperCharacter P e c hc J hNJ B hB hirr).character ⟨(v : V), v.property.1⟩ /
        (upperCharacter P e c hc J hNJ B hB hirr).character 1 =
      (lowerCharacter P e c hc J hNJ B hB hirr).character v /
        (lowerCharacter P e c hc J hNJ B hB hirr).character 1 := by
  rw [upperCharacter_affords, lowerCharacter_affords]
  have hu1 : (upperRepresentation P e c hc J B hB).character 1 =
      (P.upperDimension : ℂ) * (Fintype.card κ : ℂ) := by simp
  have hl1 : (lowerRepresentation P e c hc J B hB).character 1 =
      (P.lowerDimension : ℂ) * (Fintype.card κ : ℂ) := by simp
  rw [hu1, hl1, upperRepresentation, lowerRepresentation,
    mappedTensorRepresentation_character, mappedTensorRepresentation_character]
  let z := (R).scalarCharacter (centralizerLift D ⟨(v : V), hv⟩)
  have hu : (upperMatrices P e c hc J ⟨(v : V), v.property.1⟩ :
      Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure) =
      (z : cyclotomicClosure) • 1 := upper_projective_scalar D R ⟨(v : V), hv⟩
  have hl : (lowerMatrices P e c hc J v :
      Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) cyclotomicClosure) =
      (z : cyclotomicClosure) • 1 :=
    lower_projective_scalar D R S ⟨(v : V), v.property.2⟩ hv
  rw [hu, hl]
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, map_mul, map_natCast]
  rw [mul_comm (closureInclusion (z : cyclotomicClosure)) (P.upperDimension : ℂ),
    mul_comm (closureInclusion (z : cyclotomicClosure)) (P.lowerDimension : ℂ),
    mul_assoc, mul_assoc]
  exact
    normalized_common_scalar_eq (P.upperDimension : ℂ) (P.lowerDimension : ℂ)
      (closureInclusion ((R).scalarCharacter (centralizerLift D ⟨(v : V), hv⟩)))
      (closureInclusion (Matrix.trace (B (πJ v) : Matrix κ κ cyclotomicClosure)))
      (Fintype.card κ : ℂ)
      (Nat.cast_ne_zero.mpr P.upperDimension_pos.ne')
      (Nat.cast_ne_zero.mpr P.lowerDimension_pos.ne')

include hNJ in
/-- The same fixed matrix pair gives the tensor-character conclusions at every
intermediate J, with the exact original matched-pair index. -/
theorem exists_intermediate_tensor_pair (hirr : ParameterIrreducible J B) :
    UJ < J ∧ (UJ).relIndex J = (N ⊓ H).relIndex N ∧ 1 < (UJ).relIndex J ∧
    ∃ χ : OrdinaryIrreducibleCharacter J, ∃ ψ : OrdinaryIrreducibleCharacter UJ,
      χ.character = (upperRepresentation P e c hc J B hB).character ∧
      ψ.character = (lowerRepresentation P e c hc J B hB).character ∧
      ψ.field = P.alpha.field ⊔ χ.field ∧
      ∀ v : UJ, (v : V) ∈ Subgroup.centralizer (N' : Set V) →
        χ.character ⟨(v : V), v.property.1⟩ / χ.character 1 = ψ.character v / ψ.character 1 :=
  ⟨MatchedPullbackData.intermediate_lower_proper P e c hc J hNJ,
    MatchedPullbackData.intermediate_index P e c hc J hNJ,
    MatchedPullbackData.intermediate_index_gt_one P e c hc J hNJ,
    upperCharacter P e c hc J hNJ B hB hirr, lowerCharacter P e c hc J hNJ B hB hirr,
    upperCharacter_affords P e c hc J hNJ B hB hirr,
    lowerCharacter_affords P e c hc J hNJ B hB hirr,
    field_compositum P e c hc J hNJ B hB hirr,
    normalized_centralizer P e c hc J hNJ B hB hirr⟩

end Feit.MatchedIntermediateCharacters



