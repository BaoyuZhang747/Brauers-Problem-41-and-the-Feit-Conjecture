import Feit.StandardMatrixFixedDeterminantR6
import Feit.LangDeterminantKernelR6
import Feit.StandardLinearFixedPointsR6
import Feit.StandardUnitaryFixedPointsR6

/-! Lang surjectivity on actual SL over the SAME algebraic closure, for the
standard coefficient and inverse-transpose coefficient Frobenius. It is derived
from the registered universal GL Lang statements by an actual fixed diagonal
determinant correction. No SL or connected block-Levi Lang premise is added. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardSpecialLinearLangR6
open Matrix FiniteFieldFixedMatricesR3 StandardMatrixFixedDeterminantR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

def linearFrobenius : MulAut (SpecialLinearGroup (Fin n) L) :=
  LinearCoefficientAutomorphismsR3.specialLinear (qFrobeniusEquiv F L)

def unitaryFrobenius : MulAut (SpecialLinearGroup (Fin n) L) :=
  (linearFrobenius F L n).trans (StandardLinearAutomorphismsR3.graph L (Fin n))

theorem linear_toGL (g : SpecialLinearGroup (Fin n) L) :
    SpecialLinearGroup.toGL (linearFrobenius F L n g)=
      FiniteClassicalLangStatementR6.linearFrobenius F L n (SpecialLinearGroup.toGL g) :=
  Units.ext rfl

theorem unitary_toGL (g : SpecialLinearGroup (Fin n) L) :
    SpecialLinearGroup.toGL (unitaryFrobenius F L n g)=
      FiniteClassicalLangStatementR6.unitaryFrobenius F L n (SpecialLinearGroup.toGL g) := by
  change SpecialLinearGroup.toGL (StandardLinearAutomorphismsR3.graph L (Fin n)
    (linearFrobenius F L n g))=_
  rw [StandardLinearAutomorphismsR3.toGL_graph,linear_toGL]
  rfl

theorem linear_fixed_iff (g : SpecialLinearGroup (Fin n) L) :
    linearFrobenius F L n g=g ↔
      SpecialLinearGroup.toGL g∈StandardLinearFixedPointsR6.fixedSL F L n := by
  rw [StandardLinearFixedPointsR6.mem_fixedSL,StandardLinearFixedPointsR6.mem_fixedGL,
    ← linear_toGL]
  constructor
  · intro h
    exact ⟨congrArg SpecialLinearGroup.toGL h,g.property⟩
  · intro h
    exact SpecialLinearGroup.toGL_injective h.1

theorem unitary_fixed_iff (g : SpecialLinearGroup (Fin n) L) :
    unitaryFrobenius F L n g=g ↔
      SpecialLinearGroup.toGL g∈StandardUnitaryFixedPointsR6.fixedSU F L n := by
  rw [StandardUnitaryFixedPointsR6.mem_fixedSU]
  change unitaryFrobenius F L n g=g ↔
    StandardUnitaryFixedPointsR6.standardF F L n (SpecialLinearGroup.toGL g)=
      SpecialLinearGroup.toGL g ∧ (SpecialLinearGroup.toGL g).val.det=1
  rw [StandardUnitaryFixedPointsR6.standardF_apply]
  change unitaryFrobenius F L n g=g ↔
    FiniteClassicalLangStatementR6.unitaryFrobenius F L n (SpecialLinearGroup.toGL g)=
      SpecialLinearGroup.toGL g ∧ _
  rw [← unitary_toGL]
  constructor
  · intro h
    exact ⟨congrArg SpecialLinearGroup.toGL h,g.property⟩
  · intro h
    exact SpecialLinearGroup.toGL_injective h.1

variable [IsAlgClosed L]

theorem linear_surjective (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
    (hn : 0<n) : Function.Surjective
      (fun g : SpecialLinearGroup (Fin n) L => g⁻¹*linearFrobenius F L n g) := by
  intro a
  obtain ⟨x,hdet,hx⟩ := LangDeterminantKernelR6.exists_kernel_solution
    (FiniteClassicalLangStatementR6.linearFrobenius F L n)
    (scalarCoefficients L (qFrobeniusEquiv F L)) GeneralLinearGroup.det
    (coefficients_det L (Fin n) (qFrobeniusEquiv F L)) (hLang n hn)
    (fixed_linear_determinant L (Fin n) (qFrobeniusEquiv F L) ⟨0,hn⟩)
    (SpecialLinearGroup.toGL a) (Units.ext a.property)
  let y : SpecialLinearGroup (Fin n) L := ⟨x.val,congrArg Units.val hdet⟩
  have hy : SpecialLinearGroup.toGL y=x := Units.ext rfl
  refine ⟨y,?_⟩
  apply SpecialLinearGroup.toGL_injective
  rw [map_mul,map_inv,linear_toGL,hy]
  exact hx

theorem unitary_surjective (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
    (hn : 0<n) : Function.Surjective
      (fun g : SpecialLinearGroup (Fin n) L => g⁻¹*unitaryFrobenius F L n g) := by
  intro a
  obtain ⟨x,hdet,hx⟩ := LangDeterminantKernelR6.exists_kernel_solution
    (FiniteClassicalLangStatementR6.unitaryFrobenius F L n)
    (scalarInverseCoefficients L (qFrobeniusEquiv F L)) GeneralLinearGroup.det
    (inverseCoefficients_det L (Fin n) (qFrobeniusEquiv F L)) (hLang n hn)
    (fixed_unitary_determinant L (Fin n) (qFrobeniusEquiv F L) ⟨0,hn⟩)
    (SpecialLinearGroup.toGL a) (Units.ext a.property)
  let y : SpecialLinearGroup (Fin n) L := ⟨x.val,congrArg Units.val hdet⟩
  have hy : SpecialLinearGroup.toGL y=x := Units.ext rfl
  refine ⟨y,?_⟩
  apply SpecialLinearGroup.toGL_injective
  rw [map_mul,map_inv,unitary_toGL,hy]
  exact hx

end Feit.StandardSpecialLinearLangR6
