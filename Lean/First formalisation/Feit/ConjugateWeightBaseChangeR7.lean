import Feit.ConjugateWeightMatrixAlgebraR7
import Feit.MatrixSubalgebraUnitFunctorR7
import Feit.GeneralLinearWeightCentralizerR6

/-! The literal same-matrix conjugate block algebra after extension to every
commutative test algebra. Equal-weight matrix units prove the range equality;
no density, reducedness or supplied matrix comparison is used. -/

noncomputable section
open scoped TensorProduct
namespace Feit.ConjugateWeightBaseChangeR7
open Matrix MatrixSubalgebraBaseChangeR7
open WeightedZeroGradeBlocksR3 ConjugateWeightMatrixAlgebraR7

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

def support : Submodule A (Matrix I I A) where
  carrier := {M | ∀ i j, w i ≠ w j → M i j=0}
  zero_mem' := by simp
  add_mem' := by intro M N hM hN i j hij; simp [hM i j hij,hN i j hij]
  smul_mem' := by intro a M hM i j hij; simp [hM i j hij]

def innerMatrix (h : GeneralLinearGroup I A) : Matrix I I A ≃ₐ[A] Matrix I I A where
  toFun X := h.val*X*h.inv
  invFun X := h.inv*X*h.val
  left_inv X := by
    change h.inv*(h.val*X*h.inv)*h.val=X
    calc
      _=(h.inv*h.val)*X*(h.inv*h.val) := by simp only [mul_assoc]
      _=X := by rw [h.inv_val]; simp
  right_inv X := by
    change h.val*(h.inv*X*h.val)*h.inv=X
    calc
      _=(h.val*h.inv)*X*(h.val*h.inv) := by simp only [mul_assoc]
      _=X := by rw [h.val_inv]; simp
  map_mul' X Y := by
    calc
      h.val*(X*Y)*h.inv=h.val*X*(h.inv*h.val)*Y*h.inv := by
        rw [h.inv_val]; simp only [mul_one,mul_assoc]
      _=(h.val*X*h.inv)*(h.val*Y*h.inv) := by simp only [mul_assoc]
  map_add' X Y := by simp only [mul_add,add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,h.val_inv]

variable (L : Type*) [Field L] [Algebra L A] (h : GeneralLinearGroup I L)

def baseMatrix : GeneralLinearGroup I A := GeneralLinearGroup.map (algebraMap L A) h

def conjugateSupport : Submodule A (Matrix I I A) :=
  (support I w A).map (innerMatrix I A (baseMatrix I A L h)).toLinearEquiv.toLinearMap

theorem mem_conjugateSupport (M : Matrix I I A) :
    M∈conjugateSupport I w A L h ↔
      ∀i j,w i≠w j → ((baseMatrix I A L h).inv*M*(baseMatrix I A L h).val) i j=0 := by
  constructor
  · rintro ⟨X,hX,rfl⟩
    change (innerMatrix I A (baseMatrix I A L h)).symm
      (innerMatrix I A (baseMatrix I A L h) X) ∈ support I w A
    rw [AlgEquiv.symm_apply_apply]
    exact hX
  · intro hM
    exact ⟨(innerMatrix I A (baseMatrix I A L h)).symm M,hM,
      (innerMatrix I A (baseMatrix I A L h)).apply_symm_apply M⟩

theorem inner_map (X : Matrix I I L) :
    (inner L I h X).map (algebraMap L A)=
      innerMatrix I A (baseMatrix I A L h) (X.map (algebraMap L A)) := by
  change (h.val*X*h.inv).map (algebraMap L A)=
    h.val.map (algebraMap L A)*X.map (algebraMap L A)*h.inv.map (algebraMap L A)
  rw [Matrix.map_mul,Matrix.map_mul]

theorem embedded_mem (b : conjugateAlgebra L I w h) :
    b.val.map (algebraMap L A)∈conjugateSupport I w A L h := by
  obtain ⟨X,hX,hb⟩ := b.property
  change inner L I h X=b.val at hb
  rw [←hb,inner_map]
  refine ⟨X.map (algebraMap L A),?_,rfl⟩
  intro i j hij
  change algebraMap L A (X i j)=0
  rw [hX i j (fun he => hij (sub_eq_zero.mp he)),map_zero]

theorem support_span (M : Matrix I I A) (hM : M∈support I w A) :
    innerMatrix I A (baseMatrix I A L h) M ∈
      Submodule.span A (Set.range (fun b : conjugateAlgebra L I w h =>
        b.val.map (algebraMap L A))) := by
  have hsum : M=∑i: I,∑j:I,M i j • Matrix.single i j (1:A) := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply]
    simp [ite_and]
  rw [hsum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  by_cases hij:w i=w j
  · let E : zeroGrade w L := ⟨Matrix.single i j 1,by
      intro r s hrs
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl,rfl⟩
      exact hrs (sub_eq_zero.mpr hij)⟩
    let b : conjugateAlgebra L I w h := ⟨inner L I h E.val,⟨E.val,E.property,rfl⟩⟩
    have hb : b.val.map (algebraMap L A)=
        innerMatrix I A (baseMatrix I A L h) (Matrix.single i j (1:A)) := by
      change (inner L I h (Matrix.single i j (1:L))).map (algebraMap L A)=_
      rw [inner_map]
      congr 1
      ext r s
      simp [Matrix.single_apply]
    apply Submodule.smul_mem
    rw [←hb]
    exact Submodule.subset_span ⟨b,rfl⟩
  · rw [hM i j hij,zero_smul]
    exact Submodule.zero_mem _

theorem range_eq_conjugateSupport :
    LinearMap.range (baseChange L A I (conjugateAlgebra L I w h)).toLinearMap=
      conjugateSupport I w A L h := by
  rw [range_eq_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨b,rfl⟩
    exact embedded_mem I w A L h b
  · rintro M ⟨X,hX,rfl⟩
    exact support_span I w A L h X hX

theorem mem_range_iff (M : Matrix I I A) :
    M∈LinearMap.range (baseChange L A I (conjugateAlgebra L I w h)).toLinearMap ↔
      ∀i j,w i≠w j → ((baseMatrix I A L h).inv*M*(baseMatrix I A L h).val) i j=0 := by
  rw [range_eq_conjugateSupport,mem_conjugateSupport]

theorem unit_points_iff (g : GeneralLinearGroup I A) :
    g∈MatrixSubalgebraUnitFunctorR7.points L A I (conjugateAlgebra L I w h) ↔
      (baseMatrix I A L h)⁻¹*g*(baseMatrix I A L h)∈
        GeneralLinearWeightCentralizerR6.centralizer I w A := by
  rw [MatrixSubalgebraUnitFunctorR7.mem_points_iff_range,mem_range_iff,mem_range_iff]
  constructor
  · intro hg
    exact (GeneralLinearWeightCentralizerR6.mem_centralizer I w A _).mpr hg.1
  · intro hg
    refine ⟨(GeneralLinearWeightCentralizerR6.mem_centralizer I w A _).mp hg,?_⟩
    have hi := (GeneralLinearWeightCentralizerR6.centralizer I w A).inv_mem hg
    have he : ((baseMatrix I A L h)⁻¹*g*(baseMatrix I A L h))⁻¹=
        (baseMatrix I A L h)⁻¹*g⁻¹*(baseMatrix I A L h) := by simp only [_root_.mul_inv_rev,inv_inv,mul_assoc]
    rw [he] at hi
    exact (GeneralLinearWeightCentralizerR6.mem_centralizer I w A _).mp hi

end Feit.ConjugateWeightBaseChangeR7
