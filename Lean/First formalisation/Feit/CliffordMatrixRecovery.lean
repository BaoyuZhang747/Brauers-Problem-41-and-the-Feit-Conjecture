import Feit.CliffordCoordinateIrreducibility
import Feit.TensorCoordinates

/-!
# Recovery in the actual matrix tensor constructor

Coefficient-field Hom coordinates extend to a complex inverse-factor
parameter. Its literal matrix tensor is equivalent to the prescribed
complex extension of the original coefficient representation.
-/

noncomputable section
open scoped TensorProduct

namespace Feit.CliffordHom

namespace InverseParameter
variable {K L G m d : Type*} [Field K] [Field L] [Group G]
  [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N (m → K)}
  {P : Extension N ρ} (B : InverseParameter P (d → K))

/-- Extend the actual coordinate operators and inverse factor coefficientwise. -/
def extendCoefficientField (φ : K →+* L) :
    InverseParameter (P.extendScalars φ) (d → L) where
  operators q := Units.map (coordinateEndScalarExtension φ).toMonoidHom (B.operators q)
  mul q r := by
    change coordinateEndScalarExtension φ _ * coordinateEndScalarExtension φ _ = _
    rw [← map_mul, B.mul, coordinateEndScalarExtension_smul]
    simp only [map_inv₀]
    rfl

@[simp] theorem extendCoefficientField_matrix (φ : K →+* L) (q : G ⧸ N) :
    LinearMap.toMatrix' ((B.extendCoefficientField φ).operators q : Module.End L (d → L)) =
      (LinearMap.toMatrix' (B.operators q : Module.End K (d → K))).map φ :=
  toMatrix_coordinateEndScalarExtension φ _

end InverseParameter

namespace Extension
variable {K G m n : Type*} [Field K] [Group G] [Finite G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N (m → K)}
  (φ : K →+* ℂ) (P : Extension N ρ) (W : Representation K G (n → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]
  [Representation.IsIrreducible (coordinateScalarExtension φ W)]
  (hAbove : ∃ f : Representation.IntertwiningMap (coordinateScalarExtension φ ρ)
    ((coordinateScalarExtension φ W).comp N.subtype), f ≠ 0)

/-- Extension of the coefficient Hom basis recovers the prescribed complex
representation by the actual complex evaluation equivalence. -/
def extendedCoordinateEvaluationEquiv :
    Representation.Equiv
      ((P.coordinateParameter W).extendCoefficientField φ).tensorRepresentation
      (coordinateScalarExtension φ W) := by
  classical
  let : Algebra K ℂ := φ.toAlgebra
  let : Fintype N := Fintype.ofFinite N
  let e := extendedMultiplicityCoordinates (L := ℂ) (ρ := ρ) W
  let B := (P.coordinateParameter W).extendCoefficientField φ
  let C := (P.extendScalars φ).recoveredParameter (coordinateScalarExtension φ W)
  have he : ∀ q x, e.symm ((B.operators q : Module.End ℂ _) x) =
      (C.operators q : Module.End ℂ _) (e.symm x) := by
    intro q x
    apply e.injective
    change e (e.symm ((P.mappedCoordinateOperators W φ q : Module.End ℂ _) x)) =
      e ((P.extendScalars φ).quotientAction (coordinateScalarExtension φ W) q (e.symm x))
    rw [e.apply_symm_apply]
    have h := (P.extendedMultiplicityCoordinates_action (L := ℂ) W q (e.symm x)).symm
    change (P.mappedCoordinateOperators W φ q : Module.End ℂ _) (e (e.symm x)) =
      e ((P.extendScalars φ).quotientAction (coordinateScalarExtension φ W) q
        (e.symm x)) at h
    simpa only [e.apply_symm_apply] using h
  exact (B.tensorEquiv C e.symm he).trans
    ((P.extendScalars φ).recoveredEvaluationEquiv (coordinateScalarExtension φ W) hAbove)

/-- The same recovery in finite normal-first product coordinates. -/
def extendedCoordinateRepresentationEquiv :
    Representation.Equiv
      ((P.coordinateParameter W).extendCoefficientField φ).coordinateRepresentation
      (coordinateScalarExtension φ W) :=
  ((P.coordinateParameter W).extendCoefficientField φ).coordinateRepresentationEquiv.symm.trans
    (P.extendedCoordinateEvaluationEquiv φ W hAbove)

open ProjectiveCochains MatchedTensorFixedness

/-- The coefficient Hom matrices recover the original representation through
the exact mapped tensor constructor used in the matched-pair construction. -/
def mappedMatrixTensorRecoveryEquiv
    (A : G → (Matrix m m K)ˣ)
    (hA : HasMatrixFactor
      (fun g h => P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N h))
      (fun g => (A g : Matrix m m K)))
    (hAmat : ∀ g, (A g : Matrix m m K) = LinearMap.toMatrix' (P.projective g).toLinearMap) :
    Representation.Equiv
      (mappedTensorRepresentation φ
        (fun g h => P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N h)) A
        (fun g => P.coordinateMatrices W (QuotientGroup.mk' N g)) hA
        (fun g h => by
          simpa only [map_mul] using
            P.coordinateMatrices_hasMatrixFactor W (QuotientGroup.mk' N g)
              (QuotientGroup.mk' N h)))
      (coordinateScalarExtension φ W) := by
  let B := (P.coordinateParameter W).extendCoefficientField φ
  let f := fun g h => P.factor (QuotientGroup.mk' N g) (QuotientGroup.mk' N h)
  let C := fun g => P.coordinateMatrices W (QuotientGroup.mk' N g)
  have hC : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (C g : Matrix (Fin (multiplicityDimension (ρ := ρ) W)) (Fin (multiplicityDimension (ρ := ρ) W)) K)) := by
    intro g h
    simpa only [f, C, map_mul] using
      P.coordinateMatrices_hasMatrixFactor W (QuotientGroup.mk' N g) (QuotientGroup.mk' N h)
  let T := B.tensorRepresentationOfUnitsEquiv (fun g h => unitMap φ (f g h))
    (fun g => matrixUnitMap φ (A g)) (fun g => matrixUnitMap φ (C g))
    (matrixFactor_map φ f (fun g => (A g : Matrix m m K)) hA)
    (inverse_matrixFactor_map φ f C hC)
    (fun g => by
      rw [coe_matrixUnitMap, hAmat, extendScalars_projective_toMatrix])
    (fun g => by
      rw [coe_matrixUnitMap, InverseParameter.extendCoefficientField_matrix]
      rfl)
  exact T.symm.trans (P.extendedCoordinateEvaluationEquiv φ W hAbove)

end Extension
end Feit.CliffordHom
