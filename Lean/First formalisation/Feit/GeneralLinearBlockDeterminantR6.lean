import Feit.GeneralLinearWeightBlocksR6
import Mathlib.LinearAlgebra.Matrix.Block

/-! The determinant of the literal equal-weight block assembly, over every
commutative coefficient ring. The matrix index and its actual weight fibers
are retained, including an empty index. No algebraic Levi claim is made. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearBlockDeterminantR6
open Matrix GeneralLinearWeightCentralizerR6 GeneralLinearWeightBlocksR6
open WeightedZeroGradeBlocksR3 (Weight Fiber)

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

theorem determinant_blocks (g : centralizer I w A) :
    g.val.val.det=∏ a : Weight w, (extract I w A g.val.val a).det := by
  let b : I → Weight w := fun i => ⟨w i,⟨i,rfl⟩⟩
  have htri : Matrix.BlockTriangular g.val.val b := by
    intro i j hij
    apply (mem_centralizer I w A g.val).mp g.property i j
    exact ne_of_gt hij
  rw [htri.det_fintype]
  apply Finset.prod_congr rfl
  intro a ha
  exact Matrix.equiv_block_det g.val.val (fun i =>
    show w i=a.val ↔ b i=a from
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)

/-- The actual product of the block determinants, with no rank restriction. -/
def productDet : Factors I w A →* Aˣ where
  toFun B := ∏ a, GeneralLinearGroup.det (B a)
  map_one' := by simp
  map_mul' B C := by simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib]

theorem productDet_apply (B : Factors I w A) :
    productDet I w A B=∏ a,GeneralLinearGroup.det (B a) := rfl

theorem determinant_centralizerEquiv (g : centralizer I w A) :
    GeneralLinearGroup.det g.val=productDet I w A (centralizerEquiv I w A g) := by
  apply Units.ext
  change g.val.val.det=↑(∏ a,GeneralLinearGroup.det (centralizerEquiv I w A g a))
  rw [Units.coe_prod]
  exact determinant_blocks I w A g

theorem determinant_assemble (B : Factors I w A) :
    GeneralLinearGroup.det (assembleUnit I w A B)=productDet I w A B := by
  have h := determinant_centralizerEquiv I w A (assembleHom I w A B)
  change GeneralLinearGroup.det (assembleUnit I w A B)=
    productDet I w A (factorsHom I w A (assembleHom I w A B)) at h
  rwa [factors_assemble] at h

variable {A} {B : Type*} [CommRing B]

theorem determinant_map (f : A →+* B) (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f g)=
      Units.map f.toMonoidHom (GeneralLinearGroup.det g) := by
  apply Units.ext
  exact (RingHom.map_det f g.val).symm

theorem productDet_map (f : A →+* B) (g : Factors I w A) :
    productDet I w B (factorsMap I w f g)=
      Units.map f.toMonoidHom (productDet I w A g) := by
  simp only [productDet_apply,map_prod]
  apply Finset.prod_congr rfl
  intro a ha
  exact determinant_map (Fiber w a) f (g a)

end Feit.GeneralLinearBlockDeterminantR6
