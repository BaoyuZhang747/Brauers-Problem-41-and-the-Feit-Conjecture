import Feit.HeckeCommutingFactorsTensorR19
import Feit.HeckeRelabelEquivalenceR19
import Feit.SourcePositiveHeckeSplitR2
import Feit.SplitMatrixTensorR2

/-! The original B1 x B2 positive rational Hecke presentation is split.
The literal simple index is Fin 1 + Fin 2; both restricted Coxeter matrices,
cross entries two, and the common positive parameter remain original source
data. The tensor decomposition and both positive type-B splittings are
constructed by retained native APIs. No matrix splitting, selected range,
character, or ten-constituent census is an input. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalHeckeSplitR50
open CoxeterHeckePresentationR2 HeckeCommutingFactorsTensorR19
open HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2

variable (M : CoxeterMatrix (Fin 1 ⊕ Fin 2)) (q : ℚ)
  (hleft : ∀ i j : Fin 1, M (Sum.inl i) (Sum.inl j) = sourceBMatrix 1 i j)
  (hright : ∀ i j : Fin 2, M (Sum.inr i) (Sum.inr j) = sourceBMatrix 2 i j)
  (hcross : ∀ (i : Fin 1) (j : Fin 2), M (Sum.inl i) (Sum.inr j) = 2)

def original_tensor :
    CoxeterHeckePresentationR2.Algebra ℚ M (fun _ => q) ≃ₐ[ℚ]
      TypeB ℚ 1 q q ⊗[ℚ] TypeB ℚ 2 q q := by
  let eL := HeckeRelabelEquivalenceR19.equivalence ℚ (leftMatrix M) (fun _ => q)
    (sourceBMatrix 1) (typeBParameters ℚ 1 q q) (Equiv.refl (Fin 1))
    (fun i j => (hleft i j).symm)
    (by intro i; change (if i.val = 0 then q else q) = q; split <;> rfl)
  let eR := HeckeRelabelEquivalenceR19.equivalence ℚ (rightMatrix M) (fun _ => q)
    (sourceBMatrix 2) (typeBParameters ℚ 2 q q) (Equiv.refl (Fin 2))
    (fun i j => (hright i j).symm)
    (by intro i; change (if i.val = 0 then q else q) = q; split <;> rfl)
  exact (decomposition M ℚ (fun _ => q) hcross).trans
    (_root_.Algebra.TensorProduct.congr eL eR)

include hleft hright hcross in
/-- Actual paired simple factors and nonzero matrix dimensions over Q. -/
theorem original_positive_split
    (hBasis : TypeBBasisInput.{0}) (hAbsolute : TypeBAbsoluteSimpleInput.{0,0})
    (hq : 0 < q) :
    ∃ (m1 m2 : ℕ) (d1 : Fin m1 → ℕ) (d2 : Fin m2 → ℕ),
      (∀ i, NeZero (d1 i)) ∧ (∀ j, NeZero (d2 j)) ∧
      Nonempty (CoxeterHeckePresentationR2.Algebra ℚ M (fun _ => q) ≃ₐ[ℚ]
        ∀ ij : Fin m1 × Fin m2,
          Matrix (Fin (d1 ij.1) × Fin (d2 ij.2))
            (Fin (d1 ij.1) × Fin (d2 ij.2)) ℚ) := by
  classical
  obtain ⟨m1, d1, hd1, ⟨e1⟩⟩ :=
    SourcePositiveHeckeSplitR2.typeB_split hBasis hAbsolute 1 (by decide) q q hq hq
  obtain ⟨m2, d2, hd2, ⟨e2⟩⟩ :=
    SourcePositiveHeckeSplitR2.typeB_split hBasis hAbsolute 2 (by decide) q q hq hq
  exact ⟨m1, m2, d1, d2, hd1, hd2,
    ⟨(original_tensor M q hleft hright hcross).trans
      (SplitMatrixTensorR2.tensorOfDecompositions ℚ
        (fun i => Fin (d1 i)) (fun j => Fin (d2 j)) e1 e2)⟩⟩

set_option pp.maxSteps 20000 in
#check original_tensor
set_option pp.maxSteps 20000 in
#check original_positive_split
end Feit.B3ConnectedOriginalHeckeSplitR50
