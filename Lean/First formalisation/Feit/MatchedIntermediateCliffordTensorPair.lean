import Feit.MatchedIntermediateClifford
import Feit.MatchedIntermediateCharacters
import Feit.TensorCoordinates

/-! The intermediate-group character bijections compute to restrictions of the same fixed coefficient-matrix pair. -/
noncomputable section

namespace Feit.MatchedIntermediateCliffordTensorPair
open Feit.MatchedPullbackData Feit.MatchedIntermediateClifford Feit.CliffordHom
open Feit.MatchedIntermediateCharacters Feit.MatchedTensorFixedness Feit.ProjectiveCochains
open Feit.MatchedTensorCompositum
open Feit.TensorCoordinates

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c) (J : Subgroup V) (hNJ : N' ≤ J)

local notation "D" => data P e c hc
local notation "U" => lowerSubgroup P c
local notation "R" => upperScalarRepresentation P e c hc
local notation "S" => lowerScalarRepresentation P e c hc
local notation "UJ" => (J ⊓ U : Subgroup V)
local notation "NJ" => N'.subgroupOf J
local notation "PU" => upperExtension P e c hc J hNJ

local instance upperNonempty : Nonempty (Fin P.upperDimension) :=
  MatchedTensorNormal.upper_dimension_nonempty P

variable {b : ℕ} (B : J ⧸ N'.subgroupOf J → (Matrix (Fin b) (Fin b) cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (factor P e c hc J q r)⁻¹)
    (fun q => (B q : Matrix (Fin b) (Fin b) cyclotomicClosure)))

/-- The inverse parameter consists literally of the mapped coefficient matrices. -/
def coefficientParameter : InverseParameter PU (Fin b → ℂ) where
  operators := matrixOperators (fun q => matrixUnitMap closureInclusion (B q))
  mul q r := by
    have hm := inverse_matrixFactor_map closureInclusion (factor P e c hc J) B hB q r
    have hl := congrArg (Matrix.toLinAlgEquiv' :
      Matrix (Fin b) (Fin b) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin b → ℂ)) hm
    simp only [map_mul, map_smul] at hl
    change Matrix.toLinAlgEquiv' (matrixUnitMap closureInclusion (B q) : Matrix (Fin b) (Fin b) ℂ) *
        Matrix.toLinAlgEquiv' (matrixUnitMap closureInclusion (B r) : Matrix (Fin b) (Fin b) ℂ) =
      ((unitMap closureInclusion (factor P e c hc J q r) : ℂˣ) : ℂ)⁻¹ •
        Matrix.toLinAlgEquiv' (matrixUnitMap closureInclusion (B (q * r)) : Matrix (Fin b) (Fin b) ℂ)
    simpa only [Units.val_inv_eq_inv_val] using hl

/-- An actual irreducible matrix parameter gives a realization in the character parametrisation. -/
def coefficientRealization
    (hirr : IsProjectivelyIrreducible (matrixOperators (fun q => matrixUnitMap closureInclusion (B q)))) :
    ParameterRealization PU where
  dimension := b
  parameter := coefficientParameter P e c hc J hNJ B hB
  irreducible := hirr

/-- The abstract Clifford tensor and the literal upper Kronecker tensor are equivalent. -/
def upperTensorEquiv : Representation.Equiv
    (coefficientParameter P e c hc J hNJ B hB).tensorRepresentation
    (upperRepresentation P e c hc J B hB) :=
  TensorCoordinates.representationEquiv _ _
    (fun v => (matrixUnitMap closureInclusion (AssociatedIntermediate.upper D R J v) :
      Matrix (Fin P.upperDimension) (Fin P.upperDimension) ℂ))
    (fun v => (matrixUnitMap closureInclusion (B (QuotientGroup.mk' NJ v)) :
      Matrix (Fin b) (Fin b) ℂ)) (fun _ _ _ => rfl) (fun _ => rfl)

/-- The lower abstract tensor uses exactly the same coefficient parameter via the quotient map. -/
def lowerTensorEquiv : Representation.Equiv
    ((coefficientParameter P e c hc J hNJ B hB).across (quotientEquivAt P e c hc J hNJ).symm
      (factors_compatible P e c hc J hNJ)).tensorRepresentation
    (lowerRepresentation P e c hc J B hB) :=
  TensorCoordinates.representationEquiv _ _
    (fun v => (matrixUnitMap closureInclusion (AssociatedIntermediate.lower D R S J v) :
      Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) ℂ))
    (fun v => (matrixUnitMap closureInclusion (B (AssociatedIntermediate.lowerQuotient (N := N') J v)) :
      Matrix (Fin b) (Fin b) ℂ)) (fun _ _ _ => rfl) (fun _ => rfl)

variable (hirr : IsProjectivelyIrreducible (matrixOperators
  (fun q => matrixUnitMap closureInclusion (B q))))

theorem upperParameterCharacter_coefficient :
    ((upperParameterCharacter P e c hc J hNJ (coefficientRealization P e c hc J hNJ B hB hirr)).val : J → ℂ) =
      (upperRepresentation P e c hc J B hB).character := by
  funext v
  rw [upperParameterCharacter_apply]
  exact congrFun (Representation.char_iso (upperTensorEquiv P e c hc J hNJ B hB)) v

/-- The constructed all-character bijection sends each coefficient tensor to its literal lower partner. -/
theorem characterEquiv_coefficient :
    ((characterEquiv P e c hc J hNJ
      (upperParameterCharacter P e c hc J hNJ (coefficientRealization P e c hc J hNJ B hB hirr))).val : UJ → ℂ) =
      (lowerRepresentation P e c hc J B hB).character := by
  rw [characterEquiv_parameter]
  funext v
  rw [lowerParameterCharacter_apply]
  exact congrFun (Representation.char_iso (lowerTensorEquiv P e c hc J hNJ B hB)) v

end Feit.MatchedIntermediateCliffordTensorPair
