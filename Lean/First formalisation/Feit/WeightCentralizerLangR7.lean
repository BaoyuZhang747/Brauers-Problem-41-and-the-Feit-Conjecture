import Feit.FiniteIndexHolonomyLangR7
import Feit.WeightCycleProductCoordinatesR7

/-! Lang surjectivity on the SAME actual equality-weight centralizer. Every
original weight orbit is retained, including its literal return permutation.
The published inputs are visibly the registered matrix statements at each
actual finite cycle field in the same L, with graph parity respected. -/

noncomputable section
open scoped Classical
namespace Feit.WeightCentralizerLangR7
open Matrix WeightedZeroGradeBlocksR3 GeneralLinearWeightCentralizerR6
open WeightCycleProductCoordinatesR7 WeightFiberCycleActionR6 WeightFiberCycleR6
open WeightCentralizerFrobeniusPowerR6 FiniteFieldFixedMatricesR3
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
  (L : Type*) [Field L]

theorem product_lang_of_cycles (graph : Bool) (f : L ≃+* L)
    (hCycles : ∀ o : Orbits I w e he, Function.Surjective
      (fun x : Fin (length I w e he o) →
          GeneralLinearGroup (Fiber w (representative I w e he o)) L =>
        x⁻¹*SkewCyclicProductLangR6.skewCyclicAction
          (localAction I w L (representative I w e he o) graph f)
          (returnAction I w L e he (representative I w e he o) (length I w e he o)
            (representative_closed I w e he o)) (length I w e he o) x)) :
    Function.Surjective (fun x : CycleFactors I w e he L =>
      x⁻¹*productAction I w e he L graph f x) := by
  intro a
  choose x hx using fun o => hCycles o (a o)
  exact ⟨x,funext hx⟩

theorem centralizer_lang_of_product (graph : Bool) (f : L ≃+* L)
    (hProduct : Function.Surjective (fun x : CycleFactors I w e he L =>
      x⁻¹*productAction I w e he L graph f x)) :
    Function.Surjective (fun x : centralizer I w L =>
      x⁻¹*action I L w e he graph f x) :=
  LangFixedTransporterR3.lang_surjective_of_equivariant_equiv
    (action I L w e he graph f) (productAction I w e he L graph f)
    (centralizerEquiv I w e he L).symm
    (fun B => (assemble_action I w e he L graph f B).symm) hProduct

end Feit.WeightCentralizerLangR7

namespace Feit.WeightCentralizerLangR7
open Matrix WeightedZeroGradeBlocksR3 GeneralLinearWeightCentralizerR6
open WeightCycleProductCoordinatesR7 WeightFiberCycleActionR6 WeightFiberCycleR6
open WeightCentralizerFrobeniusPowerR6 FiniteFieldFixedMatricesR3
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)

theorem linear_cycle_lang (o : Orbits I w e he) :
    letI : Finite (field F L (length I w e he o)) :=
      finite F L _ (length_pos I w e he o)
    letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
    LinearStatement (field F L (length I w e he o)) L → Function.Surjective
      (fun x : Fin (length I w e he o) →
          GeneralLinearGroup (Fiber w (representative I w e he o)) L =>
        x⁻¹*SkewCyclicProductLangR6.skewCyclicAction
          (localAction I w L (representative I w e he o) false (qFrobeniusEquiv F L))
          (returnAction I w L e he (representative I w e he o) (length I w e he o)
            (representative_closed I w e he o)) (length I w e he o) x) := by
  letI : Nonempty (Fiber w (representative I w e he o)) :=
    ⟨⟨Classical.choose (representative I w e he o).property,
      Classical.choose_spec (representative I w e he o).property⟩⟩
  exact FiniteIndexHolonomyLangR7.linear_cycle_lang F L
    (Fiber w (representative I w e he o))
    (returnPermutation I w e he (representative I w e he o) (length I w e he o)
      (representative_closed I w e he o)) (length I w e he o) (length_pos I w e he o)

theorem graph_even_cycle_lang (o : Orbits I w e he) (ho : Even (length I w e he o)) :
    letI : Finite (field F L (length I w e he o)) :=
      finite F L _ (length_pos I w e he o)
    letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
    LinearStatement (field F L (length I w e he o)) L → Function.Surjective
      (fun x : Fin (length I w e he o) →
          GeneralLinearGroup (Fiber w (representative I w e he o)) L =>
        x⁻¹*SkewCyclicProductLangR6.skewCyclicAction
          (localAction I w L (representative I w e he o) true (qFrobeniusEquiv F L))
          (returnAction I w L e he (representative I w e he o) (length I w e he o)
            (representative_closed I w e he o)) (length I w e he o) x) := by
  letI : Nonempty (Fiber w (representative I w e he o)) :=
    ⟨⟨Classical.choose (representative I w e he o).property,
      Classical.choose_spec (representative I w e he o).property⟩⟩
  exact FiniteIndexHolonomyLangR7.unitary_even_cycle_lang F L
    (Fiber w (representative I w e he o))
    (returnPermutation I w e he (representative I w e he o) (length I w e he o)
      (representative_closed I w e he o)) (length I w e he o) (length_pos I w e he o) ho

theorem graph_odd_cycle_lang (o : Orbits I w e he) (ho : Odd (length I w e he o)) :
    letI : Finite (field F L (length I w e he o)) :=
      finite F L _ (length_pos I w e he o)
    letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
    UnitaryStatement (field F L (length I w e he o)) L → Function.Surjective
      (fun x : Fin (length I w e he o) →
          GeneralLinearGroup (Fiber w (representative I w e he o)) L =>
        x⁻¹*SkewCyclicProductLangR6.skewCyclicAction
          (localAction I w L (representative I w e he o) true (qFrobeniusEquiv F L))
          (returnAction I w L e he (representative I w e he o) (length I w e he o)
            (representative_closed I w e he o)) (length I w e he o) x) := by
  letI : Nonempty (Fiber w (representative I w e he o)) :=
    ⟨⟨Classical.choose (representative I w e he o).property,
      Classical.choose_spec (representative I w e he o).property⟩⟩
  exact FiniteIndexHolonomyLangR7.unitary_odd_cycle_lang F L
    (Fiber w (representative I w e he o))
    (returnPermutation I w e he (representative I w e he o) (length I w e he o)
      (representative_closed I w e he o)) (length I w e he o) (length_pos I w e he o) ho

theorem linear_lang
    (hLang : ∀ o : Orbits I w e he,
      letI : Finite (field F L (length I w e he o)) :=
        finite F L _ (length_pos I w e he o)
      letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
      LinearStatement (field F L (length I w e he o)) L) :
    Function.Surjective (fun x : centralizer I w L =>
      x⁻¹*action I L w e he false (qFrobeniusEquiv F L) x) := by
  apply centralizer_lang_of_product I w e he L false (qFrobeniusEquiv F L)
  apply product_lang_of_cycles I w e he L false (qFrobeniusEquiv F L)
  intro o
  exact linear_cycle_lang F L I w e he o (hLang o)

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
    Function.Surjective (fun x : centralizer I w L =>
      x⁻¹*action I L w e he true (qFrobeniusEquiv F L) x) := by
  apply centralizer_lang_of_product I w e he L true (qFrobeniusEquiv F L)
  apply product_lang_of_cycles I w e he L true (qFrobeniusEquiv F L)
  intro o
  rcases Nat.even_or_odd (length I w e he o) with ho | ho
  · exact graph_even_cycle_lang F L I w e he o ho (hEven o ho)
  · exact graph_odd_cycle_lang F L I w e he o ho (hOdd o ho)

end Feit.WeightCentralizerLangR7
