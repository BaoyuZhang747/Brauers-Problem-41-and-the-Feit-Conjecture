import Feit.FourTermSemilinearTraceR23
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! A coefficient-fixed matrix of fourth power one is an actual Frobenius
coboundary when the coefficient automorphism has order four. The proof
selects a fixed basis of the SAME coordinate space and uses its columns.
No division by four or normalization of a prescribed subgroup is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.ConstantFourthMatrixDescentR23
open Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def matrixEnd : GeneralLinearGroup I K →* AddMonoid.End (I → K) where
  toFun A := A.val.mulVecLin.toAddMonoidHom
  map_one' := by
    ext v i
    change ((1 : Matrix I I K) *ᵥ v) i = v i
    exact congrFun (Matrix.one_mulVec v) i
  map_mul' A B := by
    ext v i
    exact congrFun (Matrix.mulVec_mulVec v A.val B.val).symm i

def coefficientEnd : (K ≃+* K) →* AddMonoid.End (I → K) where
  toFun sigma :=
    { toFun := fun v i => sigma (v i)
      map_zero' := by ext i; exact map_zero sigma
      map_add' := by intro v w; ext i; exact map_add sigma (v i) (w i) }
  map_one' := by ext v i; rfl
  map_mul' sigma tau := by ext v i; rfl

theorem matrix_coefficient_commute (A : GeneralLinearGroup I K) (sigma : K ≃+* K)
    (hA : GeneralLinearGroup.map sigma.toRingHom A = A) :
    Commute (matrixEnd A) (coefficientEnd sigma) := by
  have hv : A.val.map sigma.toRingHom = A.val := congrArg Units.val hA
  ext v i
  change (A.val *ᵥ (fun j => sigma (v j))) i = sigma ((A.val *ᵥ v) i)
  change (A.val *ᵥ (fun j => sigma (v j))) i =
    sigma.toRingHom ((A.val *ᵥ v) i)
  rw [RingHom.map_mulVec sigma.toRingHom, hv]
  rfl

def twistedEnd (A : GeneralLinearGroup I K) (sigma : K ≃+* K) :
    AddMonoid.End (I → K) := matrixEnd A⁻¹ * coefficientEnd sigma

theorem twistedEnd_smul (A : GeneralLinearGroup I K) (sigma : K ≃+* K)
    (a : K) (v : I → K) :
    twistedEnd A sigma (a • v) = sigma a • twistedEnd A sigma v := by
  change (A⁻¹).val.mulVecLin (fun i => sigma (a * v i)) =
    sigma a • (A⁻¹).val.mulVecLin (fun i => sigma (v i))
  simp only [map_mul]
  exact (A⁻¹).val.mulVecLin.map_smul (sigma a) (fun i => sigma (v i))

theorem twistedEnd_pow_four (A : GeneralLinearGroup I K) (sigma : K ≃+* K)
    (hA : GeneralLinearGroup.map sigma.toRingHom A = A)
    (hfour : A ^ 4 = 1) (hsigma : sigma ^ 4 = 1) :
    twistedEnd A sigma ^ 4 = 1 := by
  have hi : GeneralLinearGroup.map sigma.toRingHom A⁻¹ = A⁻¹ := by
    rw [map_inv, hA]
  rw [twistedEnd, (matrix_coefficient_commute A⁻¹ sigma hi).mul_pow,
    ← map_pow, ← map_pow, inv_pow, hfour, hsigma, inv_one, map_one,
    map_one, mul_one]

def basisUnit (b : Module.Basis I K (I → K)) : GeneralLinearGroup I K :=
  Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun.symm)

theorem basisUnit_entry (b : Module.Basis I K (I → K)) (i j : I) :
    (basisUnit b).val i j = b j i := by
  change (b.equivFun.symm (Pi.single j 1)) i = b j i
  simp [Module.Basis.equivFun_symm_apply, Pi.single_apply, ite_apply]

theorem exists_conjugator (A : GeneralLinearGroup I K) (sigma : K ≃+* K)
    (hA : GeneralLinearGroup.map sigma.toRingHom A = A)
    (hfour : A ^ 4 = 1) (hsigma : orderOf sigma = 4) :
    ∃ C : GeneralLinearGroup I K, GeneralLinearGroup.map sigma.toRingHom C = A * C := by
  have hs : sigma ^ 4 = 1 := by
    simpa only [hsigma] using (pow_orderOf_eq_one sigma)
  have ht := twistedEnd_pow_four A sigma hA hfour hs
  have htpoint : ∀ v, twistedEnd A sigma (twistedEnd A sigma
      (twistedEnd A sigma (twistedEnd A sigma v))) = v := by
    intro v
    exact DFunLike.congr_fun ht v
  obtain ⟨b, hb⟩ := FourTermSemilinearTraceR23.exists_fixed_basis
    (Pi.basisFun K I) (twistedEnd A sigma) sigma hsigma
    (twistedEnd_smul A sigma) htpoint
  refine ⟨basisUnit b, ?_⟩
  have hcolumn (j : I) : (fun i => sigma (b j i)) = A.val *ᵥ b j := by
    have h := congrArg (fun v => A.val *ᵥ v) (hb j)
    change A.val *ᵥ ((A⁻¹).val *ᵥ (fun i => sigma (b j i))) = A.val *ᵥ b j at h
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mulVec] using h
  apply Units.ext
  ext i j
  change sigma ((basisUnit b).val i j) = (A.val * (basisUnit b).val) i j
  simp only [basisUnit_entry, Matrix.mul_apply]
  exact congrFun (hcolumn j) i

theorem conjugation_square (A C : GeneralLinearGroup I K) (sigma : K ≃+* K)
    (hC : GeneralLinearGroup.map sigma.toRingHom C = A * C)
    (g : GeneralLinearGroup I K) :
    GeneralLinearGroup.map sigma.toRingHom (C⁻¹ * g * C) =
      C⁻¹ * (A⁻¹ * GeneralLinearGroup.map sigma.toRingHom g * A) * C := by
  rw [map_mul, map_mul, map_inv, hC, _root_.mul_inv_rev]
  group

end Feit.ConstantFourthMatrixDescentR23
