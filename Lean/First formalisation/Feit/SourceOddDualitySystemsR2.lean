import Feit.OddDualityTensorMatricesR2
import Feit.InvariantCyclotomicCommonSystemsR2
import Feit.MatchedTensorNormal

/-! Actual associated coefficient systems and tensor for the literal source
odd-multiplicity duality problem. The only realization inputs are the two
published Brauer realizations on constructed finite covers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceOddDualitySystemsR2
open ProjectiveMatrixDuality OddDualityFiberGeometryR2

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal]
  (χ : Irr N) (β : Irr (N ⊓ H : Subgroup A))
  (hcover : N ⊔ H = ⊤)
  (hχ : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
  (hβ : ∀ h : H, ∀ m : (N ⊓ H : Subgroup A),
    β (CoprimeMultiplicitySourceGeometryR2.intersectionAction N H h m) = β m)

abbrev lowerOrdinary := CoprimeMultiplicitySourceGeometryR2.lowerCharacter N H β.realization

omit [Finite A] [N.Normal] in
theorem upper_character_field : characterField χ.realization.representation.character = χ.field :=
  χ.realization_field

omit [Finite A] [N.Normal] in
theorem lower_character_field :
    characterField (lowerOrdinary N H β).representation.character = β.field :=
  (CoprimeMultiplicitySourceGeometryR2.lowerCharacter_field N H β.realization).trans
    β.realization_field

local instance : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
local instance : Representation.IsIrreducible (lowerOrdinary N H β).representation :=
  (lowerOrdinary N H β).irreducible
local instance : Nonempty (Fin χ.realization.dimension) := ⟨⟨0, χ.realization.degree_pos⟩⟩
local instance : Nonempty (Fin (lowerOrdinary N H β).dimension) :=
  ⟨⟨0, (lowerOrdinary N H β).degree_pos⟩⟩

include hχ in
omit [Finite A] in
theorem upperInvariant (a : A) (n : N) :
    χ.realization.representation.character (conjugationAction N a n) =
      χ.realization.representation.character n := by
  change χ.realization.character _ = χ.realization.character _
  simpa only [χ.realization_character] using hχ a n

include hβ in
omit [Finite A] in
theorem lowerInvariant (h : H) (m : N.subgroupOf H) :
    (lowerOrdinary N H β).representation.character (conjugationAction (N.subgroupOf H) h m) =
      (lowerOrdinary N H β).representation.character m := by
  apply CoprimeMultiplicitySourceGeometryR2.lowerCharacter_invariant N H β.realization
  intro h m
  simpa only [β.realization_character] using hβ h m

local notation "ρ" => χ.realization.representation
local notation "τ" => OrdinaryIrreducibleCharacter.representation (lowerOrdinary N H β)
local notation "e" => CoprimeMultiplicitySourceGeometryR2.quotientEquiv N H hcover
local notation "hi" => upperInvariant N χ hχ
local notation "hj" => lowerInvariant N H β hβ

abbrev Coefficients := InvariantCyclotomicCommonSystemsR2.Coefficients
  N (N.subgroupOf H) ρ τ hi hj e
abbrev upperFactor := InvariantCyclotomicCommonSystemsR2.upperFactor
  N (N.subgroupOf H) ρ τ hi hj e
abbrev lowerFactor := InvariantCyclotomicCommonSystemsR2.lowerFactor
  N (N.subgroupOf H) ρ τ hi hj e
abbrev coefficientInclusion := InvariantCyclotomicCommonSystemsR2.coefficientInclusion
  N (N.subgroupOf H) ρ τ hi hj e
abbrev UpperCover := InvariantCyclotomicCommonSystemsR2.UpperCover
  N (N.subgroupOf H) ρ τ hi hj e
abbrev LowerCover := InvariantCyclotomicCommonSystemsR2.LowerCover
  N (N.subgroupOf H) ρ τ hi hj e

variable (hA : BrauerRealisationInput (UpperCover N H χ β hcover hχ hβ))
  (hB : BrauerRealisationInput (LowerCover N H χ β hcover hχ hβ))

abbrev upperNormal := InvariantCyclotomicCommonSystemsR2.upperNormal
  N (N.subgroupOf H) ρ τ hi hj e hA
abbrev lowerNormal := InvariantCyclotomicCommonSystemsR2.lowerNormal
  N (N.subgroupOf H) ρ τ hi hj e hB
abbrev upper := InvariantCyclotomicCommonSystemsR2.upper
  N (N.subgroupOf H) ρ τ hi hj e hA
abbrev lower := InvariantCyclotomicCommonSystemsR2.lower
  N (N.subgroupOf H) ρ τ hi hj e hB

local notation "X" => upper N H χ β hcover hχ hβ hA
local notation "Y" => lower N H χ β hcover hχ hβ hB
local notation "αu" => upperFactor N H χ β hcover hχ hβ
local notation "αl" => lowerFactor N H χ β hcover hχ hβ
local notation "ιc" => coefficientInclusion N H χ β hcover hχ hβ

theorem upper_one : X 1 = 1 :=
  InvariantCyclotomicCommonSystemsR2.upper_one N (N.subgroupOf H) ρ τ hi hj e hA
theorem lower_one : Y 1 = 1 :=
  InvariantCyclotomicCommonSystemsR2.lower_one N (N.subgroupOf H) ρ τ hi hj e hB

theorem upper_mul (a b : A) : X a * X b =
    scalar (ιc (αu (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * X (a * b) :=
  InvariantCyclotomicCommonSystemsR2.upper_mul N (N.subgroupOf H) ρ τ hi hj e hA a b
theorem lower_mul (a b : H) : Y a * Y b =
    scalar (ιc (αl (QuotientGroup.mk' N a.val) (QuotientGroup.mk' N b.val))) * Y (a * b) :=
  InvariantCyclotomicCommonSystemsR2.lower_mul N (N.subgroupOf H) ρ τ hi hj e hB a b

theorem upper_normal (n : N) : X n.val =
    representationMatrixOver (upperNormal N H χ β hcover hχ hβ hA) n :=
  InvariantCyclotomicCommonSystemsR2.upper_normal N (N.subgroupOf H) ρ τ hi hj e hA n
theorem lower_normal (m : N.subgroupOf H) : Y m.val =
    representationMatrixOver (lowerNormal N H χ β hcover hχ hβ hB) m :=
  InvariantCyclotomicCommonSystemsR2.lower_normal N (N.subgroupOf H) ρ τ hi hj e hB m

theorem upper_normal_character (n : N) :
    ((upperNormal N H χ β hcover hχ hβ hA).character n : ℂ) = χ n := by
  rw [InvariantCyclotomicCommonSystemsR2.upper_normal_character]
  exact congrFun χ.realization_character n
theorem lower_normal_character (m : N.subgroupOf H) :
    ((lowerNormal N H χ β hcover hχ hβ hB).character m : ℂ) =
      β (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N H m) := by
  rw [InvariantCyclotomicCommonSystemsR2.lower_normal_character]
  exact congrFun β.realization_character _

local notation "p1" => upper_one N H χ β hcover hχ hβ hA
local notation "q1" => lower_one N H χ β hcover hχ hβ hB
local notation "pmul" => upper_mul N H χ β hcover hχ hβ hA
local notation "qmul" => lower_mul N H χ β hcover hχ hβ hB

abbrev tensor := OddDualityTensorMatricesR2.tensor N H X Y
abbrev normalRepresentation := OddDualityTensorMatricesR2.normalRepresentation
  N H αu αl ιc X Y p1 q1 pmul qmul
abbrev tensorFactor := OddDualityTensorMatricesR2.quotientFactor N H αu αl hcover

/-- The actual normal tensor has the original source theta, in the original
N times intersection coordinates. -/
theorem normal_character (n : normal N H) :
    ((normalRepresentation N H χ β hcover hχ hβ hA hB).character n : ℂ) =
      theta N H χ β n := by
  obtain ⟨⟨n, m⟩, rfl⟩ := (normalEquiv N H).surjective n
  rw [OddDualityTensorMatricesR2.normalRepresentation_character,
    theta_normalEquiv, ← VirtualFiberProduct.irr_inv]
  simp only [IntermediateField.coe_mul]
  let m' : N.subgroupOf H := (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N H).symm m
  change ((Matrix.trace (X n.val).val : cyclotomicClosure) : ℂ) *
    ((Matrix.trace ((Y m'.val)⁻¹).val : cyclotomicClosure) : ℂ) =
      χ n * β m⁻¹
  rw [upper_normal, lower_normal, ← map_inv]
  have ht {d : ℕ} {G : Type} [Group G]
      (R : Representation cyclotomicClosure G (Fin d → cyclotomicClosure)) (g : G) :
      Matrix.trace (representationMatrixOver R g : Matrix (Fin d) (Fin d) cyclotomicClosure) =
        R.character g :=
    (LinearMap.trace_eq_matrix_trace cyclotomicClosure (Pi.basisFun _ _) (R g)).symm
  rw [ht, ht, upper_normal_character, lower_normal_character]
  rfl

/-- Absolute irreducibility is proved from the constructed actual tensor
character, not supplied as a premise. -/
theorem normal_absolutely_irreducible : Representation.IsIrreducible
    (coordinateScalarExtension cyclotomicClosure.subtype
      (normalRepresentation N H χ β hcover hχ hβ hA hB)) := by
  let : Representation.IsIrreducible (theta N H χ β).realization.representation :=
    (theta N H χ β).realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq (theta N H χ β).realization.representation
  funext n
  rw [coordinateScalarExtension_character]
  exact (congrFun (theta N H χ β).realization_character n).trans
    (normal_character N H χ β hcover hχ hβ hA hB n).symm

end Feit.SourceOddDualitySystemsR2
