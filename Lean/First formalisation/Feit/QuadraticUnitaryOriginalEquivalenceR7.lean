import Feit.QuadraticUnitaryOriginalPointsR7

/-! The actual tensor Gram groups at the ORIGINAL base field have exactly
the original standard GU/SU points. The tensor right-unit equivalence gives
both inverses, so no density, splitting or finite-point exhaustiveness input
is used. The forward maps are the previously proved k tensor 1 inclusions. -/

noncomputable section
open scoped TensorProduct
namespace Feit.QuadraticUnitaryOriginalEquivalenceR7
open Matrix QuadraticFiniteFieldTraceOneR2 QuadraticUnitaryOriginalPointsR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def tensorUnit : K ⊗[F] F ≃+* K := (Algebra.TensorProduct.rid F F K).toRingEquiv

theorem tensorUnit_symm (k : K) : (tensorUnit F K).symm k=k ⊗ₜ[F] (1:F) := rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem tensorUnit_intertwines (x : K ⊗[F] F) :
    tensorUnit F K (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad F x)=
      sigma F K hquad (tensorUnit F K x) :=
  RingInvolutionUnitaryTransportR7.symm_intertwines K (sigma F K hquad).toRingEquiv
    (K ⊗[F] F) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad F).toRingEquiv
    (tensorUnit F K).symm (fun _ => rfl) x

def equivGU : standardGU F K hquad n ≃*
    QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad F :=
  (standardEquiv F K hquad n).trans
    (RingInvolutionUnitaryTransportR7.equiv (Fin n) K (sigma F K hquad).toRingEquiv
      (K ⊗[F] F) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad F).toRingEquiv
      (tensorUnit F K).symm (fun _ => rfl))

theorem equivGU_apply (g : standardGU F K hquad n) :
    equivGU F K hquad n g=baseChangeGU F K hquad n F g := by
  apply Subtype.ext
  apply Units.ext
  rfl

theorem equivGU_symm_toGL (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad F) :
    ((equivGU F K hquad n).symm g).val=GeneralLinearGroup.map (tensorUnit F K).toRingHom g.val := rfl

def standardSpecialEquiv : standardSU F K hquad n ≃*
    RingInvolutionUnitaryTransportR7.special (Fin n) K (sigma F K hquad).toRingEquiv where
  toFun g := ⟨standardEquiv F K hquad n (toGU F K hquad n g),
    Units.ext ((mem_standardSU F K hquad n g.val).mp g.property).2⟩
  invFun g := ⟨g.val.val,(mem_standardSU F K hquad n g.val.val).mpr
    ⟨((standardEquiv F K hquad n).symm g.val).property,congrArg Units.val g.property⟩⟩
  left_inv g := rfl
  right_inv g := rfl
  map_mul' g h := rfl

def equivSU : standardSU F K hquad n ≃*
    QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad F :=
  (standardSpecialEquiv F K hquad n).trans
    (RingInvolutionUnitaryTransportR7.specialEquiv (Fin n) K (sigma F K hquad).toRingEquiv
      (K ⊗[F] F) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad F).toRingEquiv
      (tensorUnit F K).symm (fun _ => rfl))

theorem equivSU_apply (g : standardSU F K hquad n) :
    equivSU F K hquad n g=baseChangeSU F K hquad n F g := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rfl

theorem equivSU_symm_toGL (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad F) :
    ((equivSU F K hquad n).symm g).val=GeneralLinearGroup.map (tensorUnit F K).toRingHom g.val.val := rfl

theorem inclusion_square (g : standardSU F K hquad n) :
    (equivSU F K hquad n g).val=equivGU F K hquad n (toGU F K hquad n g) := rfl

theorem inclusion_symm_square (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad F) :
    toGU F K hquad n ((equivSU F K hquad n).symm g)=(equivGU F K hquad n).symm g.val := rfl

end Feit.QuadraticUnitaryOriginalEquivalenceR7
