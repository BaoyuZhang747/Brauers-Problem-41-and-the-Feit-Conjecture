import Feit.HeckeRelabelEquivalenceR19
import Feit.HeckeCommutingFactorsTensorR19
import Feit.HeckeA4PairParametersR19

/-! The quotient dictionary for two labeled A4 factors. Constant parameters
are derived from the same odd-edge and permutation laws and one degree
anchor. The labeling, block-matrix and permutation identities remain
explicit geometric obligations; no E8 recognition or splitness is asserted. -/
noncomputable section
open scoped TensorProduct
namespace Feit.HeckeA4PairDecompositionR19
open CoxeterHeckePresentationR2 HeckeCommutingFactorsTensorR19

variable {ι : Type*} (M : CoxeterMatrix ι) (param : ι → ℚ)
  (ell : (Fin 4 ⊕ Fin 4) ≃ ι)
  (hleft : ∀ i j : Fin 4,
    M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
  (hright : ∀ i j : Fin 4,
    M (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j)
  (hcross : ∀ i j : Fin 4, M (ell (Sum.inl i)) (ell (Sum.inr j)) = 2)
  (hodd : ∀ i j, ¬Even (M i j) → param i = param j)
  (tau : Equiv.Perm ι)
  (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
  (hparam : ∀ i, param (tau i) = param i)
  (q : ℚ) (hanchor : param (ell (Sum.inl 0)) = q)

include hleft hodd htau hparam hanchor in
theorem constant_parameter (i : ι) : param i = q :=
  HeckeA4PairParametersR19.parameter_eq_of_anchor
    M param ell hleft hodd tau htau hparam q hanchor i

def relabel : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
    CoxeterHeckePresentationR2.Algebra ℚ (M.reindex ell.symm) (fun a => param (ell a)) :=
  HeckeRelabelEquivalenceR19.equivalence ℚ M param
    (M.reindex ell.symm) (fun a => param (ell a)) ell.symm
    (by
      intro i j
      change M (ell (ell.symm i)) (ell (ell.symm j)) = M i j
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    (by intro i; exact congrArg param (ell.apply_symm_apply i))

@[simp] theorem relabel_generator (a : Fin 4 ⊕ Fin 4) :
    relabel M param ell (generator ℚ M param (ell a)) =
      generator ℚ (M.reindex ell.symm) (fun b => param (ell b)) a := by
  rw [relabel, HeckeRelabelEquivalenceR19.equivalence_generator, Equiv.symm_apply_apply]

def leftEquiv :
    CoxeterHeckePresentationR2.Algebra ℚ (leftMatrix (M.reindex ell.symm))
      (fun i => param (ell (Sum.inl i))) ≃ₐ[ℚ] TypeA ℚ 5 q :=
  HeckeRelabelEquivalenceR19.equivalence ℚ _ _
    (CoxeterMatrix.A 4) (fun _ => q) (Equiv.refl (Fin 4))
    (by intro i j; exact (hleft i j).symm)
    (by
      intro i
      exact (constant_parameter M param ell hleft hodd tau htau hparam q hanchor
        (ell (Sum.inl i))).symm)

@[simp] theorem leftEquiv_generator (i : Fin 4) :
    leftEquiv M param ell hleft hodd tau htau hparam q hanchor
      (generator ℚ (leftMatrix (M.reindex ell.symm))
        (fun j => param (ell (Sum.inl j))) i) =
      generator ℚ (CoxeterMatrix.A 4) (fun _ => q) i :=
  HeckeRelabelEquivalenceR19.equivalence_generator ℚ _ _ _ _ _ _ _ i

def rightEquiv :
    CoxeterHeckePresentationR2.Algebra ℚ (rightMatrix (M.reindex ell.symm))
      (fun i => param (ell (Sum.inr i))) ≃ₐ[ℚ] TypeA ℚ 5 q :=
  HeckeRelabelEquivalenceR19.equivalence ℚ _ _
    (CoxeterMatrix.A 4) (fun _ => q) (Equiv.refl (Fin 4))
    (by intro i j; exact (hright i j).symm)
    (by
      intro i
      exact (constant_parameter M param ell hleft hodd tau htau hparam q hanchor
        (ell (Sum.inr i))).symm)

@[simp] theorem rightEquiv_generator (i : Fin 4) :
    rightEquiv M param ell hleft hright hodd tau htau hparam q hanchor
      (generator ℚ (rightMatrix (M.reindex ell.symm))
        (fun j => param (ell (Sum.inr j))) i) =
      generator ℚ (CoxeterMatrix.A 4) (fun _ => q) i :=
  HeckeRelabelEquivalenceR19.equivalence_generator ℚ _ _ _ _ _ _ _ i

def decomposition : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
    TypeA ℚ 5 q ⊗[ℚ] TypeA ℚ 5 q :=
  (relabel M param ell).trans
    ((HeckeCommutingFactorsTensorR19.decomposition (M.reindex ell.symm) ℚ
      (fun a => param (ell a)) hcross).trans
      (Algebra.TensorProduct.congr
        (leftEquiv M param ell hleft hodd tau htau hparam q hanchor)
        (rightEquiv M param ell hleft hright hodd tau htau hparam q hanchor)))

@[simp] theorem decomposition_left_generator (i : Fin 4) :
    decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor
      (generator ℚ M param (ell (Sum.inl i))) =
        generator ℚ (CoxeterMatrix.A 4) (fun _ => q) i ⊗ₜ[ℚ] 1 := by
  simp only [decomposition, AlgEquiv.trans_apply, relabel_generator]
  rw [HeckeCommutingFactorsTensorR19.decomposition_left_generator
    (M.reindex ell.symm) ℚ (fun a => param (ell a)) hcross i]
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change
    leftEquiv M param ell hleft hodd tau htau hparam q hanchor
      (generator ℚ (leftMatrix (M.reindex ell.symm))
        (fun j => param (ell (Sum.inl j))) i) ⊗ₜ[ℚ]
      rightEquiv M param ell hleft hright hodd tau htau hparam q hanchor 1 = _
  rw [leftEquiv_generator, map_one]

@[simp] theorem decomposition_right_generator (i : Fin 4) :
    decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor
      (generator ℚ M param (ell (Sum.inr i))) =
        1 ⊗ₜ[ℚ] generator ℚ (CoxeterMatrix.A 4) (fun _ => q) i := by
  simp only [decomposition, AlgEquiv.trans_apply, relabel_generator]
  rw [HeckeCommutingFactorsTensorR19.decomposition_right_generator
    (M.reindex ell.symm) ℚ (fun a => param (ell a)) hcross i]
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change
    leftEquiv M param ell hleft hodd tau htau hparam q hanchor 1 ⊗ₜ[ℚ]
      rightEquiv M param ell hleft hright hodd tau htau hparam q hanchor
        (generator ℚ (rightMatrix (M.reindex ell.symm))
          (fun j => param (ell (Sum.inr j))) i) = _
  rw [rightEquiv_generator, map_one]

@[simp] theorem decomposition_symm_left_generator (i : Fin 4) :
    (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).symm
      (generator ℚ (CoxeterMatrix.A 4) (fun _ => q) i ⊗ₜ[ℚ] 1) =
        generator ℚ M param (ell (Sum.inl i)) := by
  apply (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).injective
  rw [AlgEquiv.apply_symm_apply, decomposition_left_generator]

@[simp] theorem decomposition_symm_right_generator (i : Fin 4) :
    (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).symm
      (1 ⊗ₜ[ℚ] generator ℚ (CoxeterMatrix.A 4) (fun _ => q) i) =
        generator ℚ M param (ell (Sum.inr i)) := by
  apply (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).injective
  rw [AlgEquiv.apply_symm_apply, decomposition_right_generator]

end Feit.HeckeA4PairDecompositionR19
