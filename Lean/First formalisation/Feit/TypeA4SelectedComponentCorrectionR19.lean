import Feit.TypeA4SplitTensorCorrectionR14
import Feit.HeckeRationalComponentSemilinearR16

/-! Place the existing rational A4 tensor correction in the SAME selected
matrix factor. Its rational provenance and period are derived. The actual
rational diagonal-factor identification and swap/opposition action remain
explicit; no new correction constructor or rational splitting is assumed proved. -/
noncomputable section
open TensorProduct
namespace Feit.TypeA4SelectedComponentCorrectionR19
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open TypeA4SplitTensorCorrectionR14 RationalHeckeCornerR2 MatrixComponentRangeR14

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A I : Type} [Ring A] [Algebra ℚ A]
  [Fintype I] [DecidableEq I] [Nonempty I]
  (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  (r : ℚ) (hr : r ≠ 0) (rhoA : TypeA ℚ 5 (r ^ 2) →ₐ[ℚ] A)
  (hrhoA : Function.Surjective rhoA) (e : A ≃ₐ[ℚ] Matrix I I ℚ)
  {K : Type*} [Field K] [CharZero K]
  {J : Type*} [Fintype J] [DecidableEq J]
  (eTensor : A ⊗[ℚ] A ≃ₐ[ℚ] Matrix J J ℚ)

def rationalEmbedding : A ⊗[ℚ] A →ₐ[ℚ] Matrix J J K :=
  ((algebraMap ℚ K).mapMatrix).toRatAlgHom.comp eTensor.toAlgHom

theorem rationalEmbedding_apply (z : A ⊗[ℚ] A) :
    rationalEmbedding (K := K) eTensor z = (eTensor z).map (algebraMap ℚ K) := rfl

def matrixUnit : (Matrix J J K)ˣ :=
  Units.map (rationalEmbedding (K := K) eTensor).toMonoidHom
    (correctionUnit hBasis hAbsolute r hr rhoA hrhoA e)

theorem matrixUnit_rational :
    (matrixUnit hBasis hAbsolute r hr rhoA hrhoA e (K := K) eTensor).val =
      (eTensor (correctionUnit hBasis hAbsolute r hr rhoA hrhoA e).val).map
        (algebraMap ℚ K) := rfl

theorem matrixUnit_pow_four :
    matrixUnit hBasis hAbsolute r hr rhoA hrhoA e (K := K) eTensor ^ 4 = 1 := by
  unfold matrixUnit
  rw [← map_pow, correctionUnit_pow_four, map_one]

theorem matrixUnit_period (m : ℕ) (hm : 4 ∣ m) :
    matrixUnit hBasis hAbsolute r hr rhoA hrhoA e (K := K) eTensor ^ m = 1 := by
  obtain ⟨a, rfl⟩ := hm
  rw [pow_mul, matrixUnit_pow_four, one_pow]

variable {H G V ι : Type*} [Ring H] [Algebra ℚ H] [Group G]
  [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eH : H ≃ₐ[ℚ] StandardMatrixProductCornerR2.MatrixProduct (K := ℚ) n)
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] H ≃ₐ[K] Representation.IntertwiningMap rho rho)
  (i : ι) (D : (Module.End K V)ˣ)

/-- The pure-tensor action of the original D supplies full selected-factor
innerness for the constructed rational unit, after scalar extension. -/
theorem component_innerness
    (eTensor : A ⊗[ℚ] A ≃ₐ[ℚ] Matrix (n i) (n i) ℚ)
    (hdiag : ∀ x y : A,
      D.val * (component n rho (matrixDecomposition n eH rho alpha) i
        (rationalEmbedding (K := K) eTensor (x ⊗ₜ[ℚ] y))).toLinearMap * D.inv =
      (component n rho (matrixDecomposition n eH rho alpha) i
        (rationalEmbedding (K := K) eTensor
          (y ⊗ₜ[ℚ] ((unit hBasis hAbsolute r hr rhoA hrhoA e).val * x *
            ((unit hBasis hAbsolute r hr rhoA hrhoA e)⁻¹).val)))).toLinearMap)
    (M : Matrix (n i) (n i) K) :
    D.val * (component n rho (matrixDecomposition n eH rho alpha) i M).toLinearMap *
        D.inv =
      (component n rho (matrixDecomposition n eH rho alpha) i
        ((matrixUnit hBasis hAbsolute r hr rhoA hrhoA e eTensor).val * M *
          (matrixUnit hBasis hAbsolute r hr rhoA hrhoA e eTensor).inv)).toLinearMap := by
  let op : Matrix (n i) (n i) K →ₗ[K] Module.End K V :=
    (Representation.IntertwiningMap.toLinearMapl rho rho).comp
      ((matrixDecomposition n eH rho alpha).toLinearMap.comp
        (LinearMap.single K (fun j => Matrix (n j) (n j) K) i))
  let B := matrixUnit hBasis hAbsolute r hr rhoA hrhoA e (K := K) eTensor
  let L : Matrix (n i) (n i) K →ₗ[K] Module.End K V :=
    { toFun := fun N => D.val * op N * D.inv
      map_add' := by intro N P; simp only [map_add, mul_add, add_mul]
      map_smul' := by
        intro a N
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  let R : Matrix (n i) (n i) K →ₗ[K] Module.End K V :=
    { toFun := fun N => op (B.val * N * B.inv)
      map_add' := by intro N P; simp only [map_add, mul_add, add_mul]
      map_smul' := by
        intro a N
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  have ht (z : A ⊗[ℚ] A) :
      L (rationalEmbedding (K := K) eTensor z) =
        R (rationalEmbedding (K := K) eTensor z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      have hb :
          B.val * rationalEmbedding (K := K) eTensor (x ⊗ₜ[ℚ] y) * B.inv =
            rationalEmbedding (K := K) eTensor
              (y ⊗ₜ[ℚ] ((unit hBasis hAbsolute r hr rhoA hrhoA e).val * x *
                ((unit hBasis hAbsolute r hr rhoA hrhoA e)⁻¹).val)) := by
        change rationalEmbedding eTensor
            (correctionUnit hBasis hAbsolute r hr rhoA hrhoA e).val *
          rationalEmbedding eTensor (x ⊗ₜ[ℚ] y) *
          rationalEmbedding eTensor
            ((correctionUnit hBasis hAbsolute r hr rhoA hrhoA e)⁻¹).val = _
        rw [← map_mul, ← map_mul, correctionUnit_conjugate]
      change D.val * op (rationalEmbedding eTensor (x ⊗ₜ[ℚ] y)) * D.inv =
        op (B.val * rationalEmbedding eTensor (x ⊗ₜ[ℚ] y) * B.inv)
      rw [hb]
      exact hdiag x y
    | add z w hz hw => simp only [map_add, hz, hw]
  have hq (N : Matrix (n i) (n i) ℚ) :
      L (N.map (algebraMap ℚ K)) = R (N.map (algebraMap ℚ K)) := by
    simpa only [rationalEmbedding_apply, AlgEquiv.apply_symm_apply] using ht (eTensor.symm N)
  obtain ⟨z, rfl⟩ := (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i)).surjective M
  change L (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i) z) =
    R (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i) z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a N =>
    rw [RationalMatrixBaseChangeR2.matrixScalarEquiv_tmul, map_smul, map_smul, hq]
  | add z w hz hw => simp only [map_add, hz, hw]

variable (sigma : K ≃+* K)
local instance : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

theorem matrixUnit_commutes
    (eTensor : A ⊗[ℚ] A ≃ₐ[ℚ] Matrix (n i) (n i) ℚ)
    (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hS : RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma S) (x : V) :
    S (component n rho (matrixDecomposition n eH rho alpha) i
      (matrixUnit hBasis hAbsolute r hr rhoA hrhoA e eTensor).val x) =
      component n rho (matrixDecomposition n eH rho alpha) i
        (matrixUnit hBasis hAbsolute r hr rhoA hrhoA e eTensor).val (S x) := by
  rw [matrixUnit_rational]
  exact HeckeRationalComponentSemilinearR16.component_rational_commutes
    n eH rho alpha sigma S hS i _ x

end Feit.TypeA4SelectedComponentCorrectionR19
