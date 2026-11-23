import Feit.RationalHeckeCornerR2
import Feit.MatrixComponentRangeR14

/-! Extend a specified matrix decomposition through a specified scalar
comparison. The full block keeps its original index. Faithfulness reflects
commutation with that block; no block fixedness is an input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.MatrixComponentScalarExtensionR19
open StandardMatrixProductCornerR2 MatrixComponentRangeR14

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

def matrixScalarEquiv (d : Type*) [Fintype d] [DecidableEq d] :
    L ⊗[K] Matrix d d K ≃ₐ[L] Matrix d d L :=
  { (matrixEquivTensor d K L).symm.toRingEquiv with
    commutes' := by
      intro a
      change (matrixEquivTensor d K L).symm (a ⊗ₜ[K] (1 : Matrix d d K)) = _
      rw [matrixEquivTensor_apply_symm]
      simp [Algebra.algebraMap_eq_smul_one] }

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

def matrixProductEquiv :
    L ⊗[K] MatrixProduct (K := K) n ≃ₐ[L] MatrixProduct (K := L) n :=
  (Algebra.TensorProduct.piRight K L L (fun i => Matrix (n i) (n i) K)).trans
    (AlgEquiv.piCongrRight (fun i => matrixScalarEquiv K L (n i)))

theorem matrixProductEquiv_tmul (a : L) (x : MatrixProduct (K := K) n) (i : ι) :
    matrixProductEquiv K L n (a ⊗ₜ[K] x) i =
      a • (x i).map (algebraMap K L) := rfl

theorem matrixProductEquiv_single_one (i : ι) :
    matrixProductEquiv K L n (1 ⊗ₜ[K] Pi.single i 1) = Pi.single i 1 := by
  funext j
  rw [matrixProductEquiv_tmul, one_smul]
  by_cases h : j = i
  · subst j
    simp
  · simp [h, Ne.symm h]

theorem matrixProductEquiv_symm_single_one (i : ι) :
    (matrixProductEquiv K L n).symm (Pi.single i 1) =
      1 ⊗ₜ[K] Pi.single i 1 := by
  apply (matrixProductEquiv K L n).injective
  rw [AlgEquiv.apply_symm_apply, matrixProductEquiv_single_one]

variable {A B : Type*} [Semiring A] [Algebra K A]
  [Semiring B] [Algebra L B]
  (φ : MatrixProduct (K := K) n ≃ₐ[K] A)
  (comparison : L ⊗[K] A ≃ₐ[L] B)

def matrixDecomposition : MatrixProduct (K := L) n ≃ₐ[L] B :=
  (matrixProductEquiv K L n).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) φ).trans comparison)

theorem matrixDecomposition_single_one (i : ι) :
    matrixDecomposition K L n φ comparison (Pi.single i 1) =
      comparison (1 ⊗ₜ[K] φ (Pi.single i 1)) := by
  change comparison ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) φ)
    ((matrixProductEquiv K L n).symm (Pi.single i 1))) = _
  rw [matrixProductEquiv_symm_single_one]
  rfl

section RationalBlock
variable [CharZero K] {R : Type*} [Semiring R] [Algebra ℚ R]
  (eR : R ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (α : K ⊗[ℚ] R ≃ₐ[K] A)

theorem rational_component (i : ι) :
    ((RationalMatrixBaseChangeR2.splitBaseChange K n eR).symm.trans α)
        (Pi.single i 1) =
      α (1 ⊗ₜ[ℚ] eR.symm (Pi.single i 1)) := by
  have h : RationalMatrixBaseChangeR2.splitBaseChange K n eR
      (1 ⊗ₜ[ℚ] eR.symm (Pi.single i 1)) = Pi.single i 1 := by
    funext j
    rw [RationalMatrixBaseChangeR2.splitBaseChange_tmul, eR.apply_symm_apply, one_smul]
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, Ne.symm hj]
  change α ((RationalMatrixBaseChangeR2.splitBaseChange K n eR).symm
    (Pi.single i 1)) = _
  apply congrArg α
  apply (RationalMatrixBaseChangeR2.splitBaseChange K n eR).injective
  rw [AlgEquiv.apply_symm_apply]
  exact h.symm
end RationalBlock

section Operators
variable {G V W : Type*} [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  (ρ : Representation K G V) (σ : Representation L G W)
  (φK : MatrixProduct (K := K) n ≃ₐ[K] Representation.IntertwiningMap ρ ρ)
  (cmp : L ⊗[K] Representation.IntertwiningMap ρ ρ ≃ₐ[L]
    Representation.IntertwiningMap σ σ)
  (F : Module.End K V →+* Module.End L W) (hF : Function.Injective F)
  (hcmp : ∀ T : Representation.IntertwiningMap ρ ρ,
    F T.toLinearMap = (cmp (1 ⊗ₜ[K] T)).toLinearMap)

include hcmp in
theorem component_map (i : ι) :
    F (component n ρ φK i 1).toLinearMap =
      (component n σ (matrixDecomposition K L n φK cmp) i 1).toLinearMap := by
  rw [hcmp]
  exact congrArg (fun T : Representation.IntertwiningMap σ σ => T.toLinearMap)
    (matrixDecomposition_single_one K L n φK cmp i).symm

include hF hcmp in
theorem component_commute_iff (U : Module.End K V) (Q : Module.End L W)
    (hU : F U = Q) (i : ι) :
    Commute U (component n ρ φK i 1).toLinearMap ↔
      Commute Q (component n σ (matrixDecomposition K L n φK cmp) i 1).toLinearMap := by
  have hb := component_map K L n ρ σ φK cmp F hcmp i
  change U * _ = _ * U ↔ Q * _ = _ * Q
  constructor
  · intro h
    have hm := congrArg F h
    simpa only [map_mul, hU, hb] using hm
  · intro h
    apply hF
    simpa only [map_mul, hU, hb] using h
end Operators

end Feit.MatrixComponentScalarExtensionR19
