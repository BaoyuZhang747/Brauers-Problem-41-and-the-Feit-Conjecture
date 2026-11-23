import Feit.TensorPairSquareActionR19
import Feit.TypeA4SplitFactorCorrectionR19

/-! Independent existing normalized units in two possibly different matrix
factors implement the square action. Their tensor product has square one.
The same rational product gives full component innerness after scalar
extension. No equal-size identification, swap unit or new scalar root is used. -/
noncomputable section
open scoped TensorProduct Kronecker
namespace Feit.TypeA4PairSquareCorrectionR19
open TensorProduct CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2
open HeckeAbsoluteSimpleInputR2 TypeA4SplitFactorCorrectionR19
open TypeA4LongestWordUnitR13 SourceHeckeCornerR2 RationalHeckeCornerR2
open MatrixComponentRangeR14 TensorPairSquareActionR19

private def tensorUnit {A B : Type*} [Ring A] [Algebra ℚ A]
    [Ring B] [Algebra ℚ B] (U : Aˣ) (V : Bˣ) : (A ⊗[ℚ] B)ˣ where
  val := U.val ⊗ₜ[ℚ] V.val
  inv := U.inv ⊗ₜ[ℚ] V.inv
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, U.val_inv, V.val_inv,
      ← Algebra.TensorProduct.one_def]
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, U.inv_val, V.inv_val,
      ← Algebra.TensorProduct.one_def]

private theorem tensorUnit_sq {A B : Type*} [Ring A] [Algebra ℚ A]
    [Ring B] [Algebra ℚ B] (U : Aˣ) (V : Bˣ) (hU : U ^ 2 = 1) (hV : V ^ 2 = 1) :
    tensorUnit U V ^ 2 = 1 := by
  have hu := congrArg Units.val (show U * U = 1 by simpa only [pow_two] using hU)
  have hv := congrArg Units.val (show V * V = 1 by simpa only [pow_two] using hV)
  change U.val * U.val = 1 at hu
  change V.val * V.val = 1 at hv
  apply Units.ext
  change (U.val ⊗ₜ[ℚ] V.val) ^ 2 = 1
  rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul, hu, hv,
    ← Algebra.TensorProduct.one_def]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (r : ℚ) (eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  (hr : r ≠ 0) (i j : ι) [Nonempty (n i)] [Nonempty (n j)]

def factorUnit (k : ι) [Nonempty (n k)] : (Matrix (n k) (n k) ℚ)ˣ :=
  TypeA4SplitTensorCorrectionR14.unit hBasis hAbsolute r hr (factor n r eA k)
    (factor_surjective n r eA k)
    (AlgEquiv.refl : Matrix (n k) (n k) ℚ ≃ₐ[ℚ] Matrix (n k) (n k) ℚ)

def pairUnit : (Matrix (n i) (n i) ℚ ⊗[ℚ] Matrix (n j) (n j) ℚ)ˣ :=
  tensorUnit (factorUnit n r eA hBasis hAbsolute hr i)
    (factorUnit n r eA hBasis hAbsolute hr j)

theorem pairUnit_sq : pairUnit n r eA hBasis hAbsolute hr i j ^ 2 = 1 :=
  tensorUnit_sq _ _
    (TypeA4SplitTensorCorrectionR14.unit_sq hBasis hAbsolute r hr
      (factor n r eA i) (factor_surjective n r eA i) _)
    (TypeA4SplitTensorCorrectionR14.unit_sq hBasis hAbsolute r hr
      (factor n r eA j) (factor_surjective n r eA j) _)

theorem pairUnit_conjugate (x : Matrix (n i) (n i) ℚ) (y : Matrix (n j) (n j) ℚ) :
    (pairUnit n r eA hBasis hAbsolute hr i j).val * (x ⊗ₜ[ℚ] y) *
      (pairUnit n r eA hBasis hAbsolute hr i j).inv =
      (eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val i * x *
        eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv i) ⊗ₜ[ℚ]
      (eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val j * y *
        eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv j) := by
  change ((factorUnit n r eA hBasis hAbsolute hr i).val ⊗ₜ[ℚ]
      (factorUnit n r eA hBasis hAbsolute hr j).val) * (x ⊗ₜ[ℚ] y) *
    ((factorUnit n r eA hBasis hAbsolute hr i).inv ⊗ₜ[ℚ]
      (factorUnit n r eA hBasis hAbsolute hr j).inv) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  rw [show (factorUnit n r eA hBasis hAbsolute hr i).val * x *
      (factorUnit n r eA hBasis hAbsolute hr i).inv = _ from
        unit_conjugation_factor n r eA hBasis hAbsolute hr i x,
    show (factorUnit n r eA hBasis hAbsolute hr j).val * y *
      (factorUnit n r eA hBasis hAbsolute hr j).inv = _ from
        unit_conjugation_factor n r eA hBasis hAbsolute hr j y]

variable {K : Type*} [Field K] [CharZero K]

def matrixEmbedding :
    Matrix (n i) (n i) ℚ ⊗[ℚ] Matrix (n j) (n j) ℚ →ₐ[ℚ]
      Matrix (n i × n j) (n i × n j) K :=
  ((algebraMap ℚ K).mapMatrix).toRatAlgHom.comp
    (SplitMatrixTensorR2.matrixTensor ℚ (n i) (n j)).toAlgHom

theorem matrixEmbedding_apply (z : Matrix (n i) (n i) ℚ ⊗[ℚ] Matrix (n j) (n j) ℚ) :
    matrixEmbedding n i j (K := K) z =
      (SplitMatrixTensorR2.matrixTensor ℚ (n i) (n j) z).map (algebraMap ℚ K) := rfl

def matrixUnit : (Matrix (n i × n j) (n i × n j) K)ˣ :=
  Units.map (matrixEmbedding n i j (K := K)).toMonoidHom
    (pairUnit n r eA hBasis hAbsolute hr i j)

theorem matrixUnit_rational :
    (matrixUnit n r eA hBasis hAbsolute hr i j (K := K)).val =
      (SplitMatrixTensorR2.matrixTensor ℚ (n i) (n j)
        (pairUnit n r eA hBasis hAbsolute hr i j).val).map (algebraMap ℚ K) := rfl

theorem matrixUnit_sq : matrixUnit n r eA hBasis hAbsolute hr i j (K := K) ^ 2 = 1 := by
  unfold matrixUnit
  rw [← map_pow, pairUnit_sq, map_one]

theorem matrixUnit_period (m : ℕ) (hm : 2 ∣ m) :
    matrixUnit n r eA hBasis hAbsolute hr i j (K := K) ^ m = 1 := by
  obtain ⟨a, rfl⟩ := hm
  rw [pow_mul, matrixUnit_sq, one_pow]

variable {G V : Type*} [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] (TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ)
  (D : (Module.End K V)ˣ)

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
local notation "Φ" => matrixDecomposition pn (ET) ρ α

theorem square_component_innerness
    (hact : ∀ a b : TypeA ℚ 5 (r ^ 2),
      D.val * (image ρ α (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
        (image ρ α (b ⊗ₜ[ℚ]
          ((deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val * a *
            (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv))).toLinearMap)
    (M : Matrix (n i × n j) (n i × n j) K) :
    (D ^ 2).val * (component pn ρ (Φ) (i, j) M).toLinearMap * (D ^ 2).inv =
      (component pn ρ (Φ) (i, j)
        ((matrixUnit n r eA hBasis hAbsolute hr i j).val * M *
          (matrixUnit n r eA hBasis hAbsolute hr i j).inv)).toLinearMap := by
  let op : Matrix (n i × n j) (n i × n j) K →ₗ[K] Module.End K V :=
    (Representation.IntertwiningMap.toLinearMapl ρ ρ).comp
      ((Φ).toLinearMap.comp
        (LinearMap.single K (fun p : ι × ι => Matrix (pn p) (pn p) K) (i, j)))
  let B := matrixUnit n r eA hBasis hAbsolute hr i j (K := K)
  let L : Matrix (n i × n j) (n i × n j) K →ₗ[K] Module.End K V :=
    { toFun := fun N => (D ^ 2).val * op N * (D ^ 2).inv
      map_add' := by intro N P; simp only [map_add, mul_add, add_mul]
      map_smul' := by
        intro a N
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  let F : Matrix (n i × n j) (n i × n j) K →ₗ[K] Module.End K V :=
    { toFun := fun N => op (B.val * N * B.inv)
      map_add' := by intro N P; simp only [map_add, mul_add, add_mul]
      map_smul' := by
        intro a N
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  have ht (z : Matrix (n i) (n i) ℚ ⊗[ℚ] Matrix (n j) (n j) ℚ) :
      L (matrixEmbedding n i j z) = F (matrixEmbedding n i j z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      have hb : B.val * matrixEmbedding n i j (x ⊗ₜ[ℚ] y) * B.inv =
          matrixEmbedding n i j
            ((eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val i * x *
              eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv i) ⊗ₜ[ℚ]
             (eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val j * y *
              eA (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv j)) := by
        change matrixEmbedding n i j (pairUnit n r eA hBasis hAbsolute hr i j).val *
          matrixEmbedding n i j (x ⊗ₜ[ℚ] y) *
          matrixEmbedding n i j (pairUnit n r eA hBasis hAbsolute hr i j).inv = _
        rw [← map_mul, ← map_mul, pairUnit_conjugate]
      change (D ^ 2).val * op (matrixEmbedding n i j (x ⊗ₜ[ℚ] y)) * (D ^ 2).inv =
        op (B.val * matrixEmbedding n i j (x ⊗ₜ[ℚ] y) * B.inv)
      rw [hb]
      exact square_component_action n eA ρ α D
        (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)) hact i j x y
    | add z w hz hw => simp only [map_add, hz, hw]
  have hq (N : Matrix (n i × n j) (n i × n j) ℚ) :
      L (N.map (algebraMap ℚ K)) = F (N.map (algebraMap ℚ K)) := by
    simpa only [matrixEmbedding_apply, AlgEquiv.apply_symm_apply] using
      ht ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n j)).symm N)
  obtain ⟨z, rfl⟩ :=
    (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n j)).surjective M
  change L (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n j) z) =
    F (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n j) z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a N =>
    rw [RationalMatrixBaseChangeR2.matrixScalarEquiv_tmul, map_smul, map_smul, hq]
  | add z w hz hw => simp only [map_add, hz, hw]

end Feit.TypeA4PairSquareCorrectionR19
