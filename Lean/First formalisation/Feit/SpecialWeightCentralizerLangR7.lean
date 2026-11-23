import Feit.WeightCentralizerLangR7
import Feit.WeightCentralizerFixedDeterminantR7
import Feit.LangDeterminantKernelR6
import Feit.LinearCoefficientAutomorphismsR3

/-! Actual determinant-one equality-weight centralizer Lang. The induced
coefficient/graph/permutation action retains the original SL inclusion.
Fixed determinant lifts are constructed inside the same centralizer, then
the proved determinant-kernel correction removes the extra determinant. -/

noncomputable section
open scoped Classical
namespace Feit.SpecialWeightCentralizerLangR7
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open GeneralLinearCentralizerDeterminantR6 WeightCentralizerFrobeniusPowerR6
open WeightCentralizerFixedDeterminantR7

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (L : Type*) [Field L]

def specialAmbient (e : Equiv.Perm I) (graph : Bool) (f : L ≃+* L) :
    MulAut (SpecialLinearGroup I L) :=
  (LinearCoefficientAutomorphismsR3.specialLinear f).trans
    (if graph then SpecialLinearCorrectedGraphR6.corrected I L e
      else SpecialLinearCorrectedGraphR6.reindex I L e)

theorem specialAmbient_toGL (e : Equiv.Perm I) (graph : Bool)
    (f : L ≃+* L) (g : SpecialLinearGroup I L) :
    SpecialLinearGroup.toGL (specialAmbient I L e graph f g)=
      ambient I L e graph f (SpecialLinearGroup.toGL g) := by
  cases graph
  · apply Units.ext; rfl
  · change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.corrected I L e
      (LinearCoefficientAutomorphismsR3.specialLinear f g))=_
    rw [SpecialLinearCorrectedGraphR6.corrected_toGL]
    change GeneralLinearCorrectedGraphR6.corrected I L e
      (SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear f g))=
      GeneralLinearCorrectedGraphR6.corrected I L e
        (MatrixGraphFrobeniusR3.coefficients f (SpecialLinearGroup.toGL g))
    apply congrArg (GeneralLinearCorrectedGraphR6.corrected I L e)
    apply Units.ext
    rfl

theorem specialAmbient_mem (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (g : SpecialLinearGroup I L) :
    specialAmbient I L e graph f g∈specialCentralizer I w L ↔
      g∈specialCentralizer I w L := by
  change SpecialLinearGroup.toGL (specialAmbient I L e graph f g)∈centralizer I w L ↔ _
  rw [specialAmbient_toGL]
  exact ambient_mem I L w e he graph f (SpecialLinearGroup.toGL g)

def specialAction (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) : MulAut (specialCentralizer I w L) where
  toFun g := ⟨specialAmbient I L e graph f g.val,
    (specialAmbient_mem I w L e he graph f g.val).mpr g.property⟩
  invFun g := ⟨(specialAmbient I L e graph f).symm g.val,by
    apply (specialAmbient_mem I w L e he graph f _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((specialAmbient I L e graph f).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((specialAmbient I L e graph f).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul (specialAmbient I L e graph f) g.val h.val)

theorem inclusion_action (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (g : specialCentralizer I w L) :
    specialInclusion I w L (specialAction I w L e he graph f g)=
      action I L w e he graph f (specialInclusion I w L g) :=
  Subtype.ext (specialAmbient_toGL I L e graph f g.val)

theorem lang_of_general (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L)
    (hLang : Function.Surjective (fun x : centralizer I w L =>
      x⁻¹*action I L w e he graph f x))
    (hFixed : ∀ b : Lˣ,scalarAction L graph f b=b →
      ∃ g : centralizer I w L,action I L w e he graph f g=g ∧ determinant I w L g=b) :
    Function.Surjective (fun x : specialCentralizer I w L =>
      x⁻¹*specialAction I w L e he graph f x) := by
  intro a
  have ha : determinant I w L (specialInclusion I w L a)=1 := Units.ext a.val.property
  obtain ⟨x,hdet,hx⟩ := LangDeterminantKernelR6.exists_kernel_solution
    (action I L w e he graph f) (scalarAction L graph f) (determinant I w L)
    (determinant_action I w L e he graph f) hLang hFixed (specialInclusion I w L a) ha
  have hm : x∈(determinant I w L).ker := hdet
  rw [determinant_ker] at hm
  obtain ⟨s,hs⟩ := hm
  refine ⟨s,?_⟩
  apply specialInclusion_injective I w L
  rw [map_mul,map_inv,inclusion_action,hs]
  exact hx

end Feit.SpecialWeightCentralizerLangR7

namespace Feit.SpecialWeightCentralizerLangR7
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open WeightCycleProductCoordinatesR7 FiniteClassicalLangStatementR6
open FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open WeightCentralizerFixedDeterminantR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j) (i₀ : I)
include i₀

theorem linear_lang
    (hLang : ∀ o : Orbits I w e he,
      letI : Finite (field F L (length I w e he o)) :=
        finite F L _ (length_pos I w e he o)
      letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
      LinearStatement (field F L (length I w e he o)) L) :
    Function.Surjective (fun x : specialCentralizer I w L =>
      x⁻¹*specialAction I w L e he false (qFrobeniusEquiv F L) x) :=
  lang_of_general I w L e he false (qFrobeniusEquiv F L)
    (WeightCentralizerLangR7.linear_lang F L I w e he hLang)
    (linear_fixed_determinant F L I w e he i₀)

theorem graph_lang
    (hEven : ∀ o : Orbits I w e he, Even (length I w e he o) →
      letI : Finite (field F L (length I w e he o)) :=
        finite F L _ (length_pos I w e he o)
      letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
      LinearStatement (field F L (length I w e he o)) L)
    (hOdd : ∀ o : Orbits I w e he, Odd (length I w e he o) →
      letI : Finite (field F L (length I w e he o)) :=
        finite F L _ (length_pos I w e he o)
      letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
      UnitaryStatement (field F L (length I w e he o)) L) :
    Function.Surjective (fun x : specialCentralizer I w L =>
      x⁻¹*specialAction I w L e he true (qFrobeniusEquiv F L) x) :=
  lang_of_general I w L e he true (qFrobeniusEquiv F L)
    (WeightCentralizerLangR7.graph_lang F L I w e he hEven hOdd)
    (graph_fixed_determinant F L I w e he i₀)

end Feit.SpecialWeightCentralizerLangR7
