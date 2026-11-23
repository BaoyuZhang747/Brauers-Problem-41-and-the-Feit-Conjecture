import Feit.WeightCentralizerFixedFieldPowerR7

/-! Positive-power Lang for the SAME literal GL/SL equality-weight carrier.
Each old Lang premise is visibly instantiated at an actual further finite
fixed subfield of E_m inside the SAME L. No equality of nested fields with
E_(m*r), and no Lang implication from a single original F instance, is used. -/

noncomputable section
namespace Feit.WeightCentralizerPowerLangR7
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerActionPowersR7
open SpecialWeightCentralizerLangR7 WeightCentralizerFixedFieldPowerR7
open WeightCycleProductCoordinatesR7 FiniteClassicalLangStatementR6
open FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
  (m : ℕ) (hm : 0<m)

theorem linear_power_lang :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (∀ o : Orbits I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m),
      letI : Finite (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) :=
        finite (field F L m) L _ (length_pos I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)
      letI : Algebra.IsAlgebraic (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=(field F L m)) (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o))
      LinearStatement (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L) →
    Function.Surjective (fun x : centralizer I w L =>
      x⁻¹*((action I L w e he false (qFrobeniusEquiv F L))^m) x) := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  intro hLang
  rw [action_fixedField_power F L I w e he false m hm,powerGraph_false]
  exact WeightCentralizerLangR7.linear_lang (field F L m) L I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) hLang

theorem graph_even_power_lang (hEvenM : Even m) :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (∀ o : Orbits I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m),
      letI : Finite (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) :=
        finite (field F L m) L _ (length_pos I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)
      letI : Algebra.IsAlgebraic (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=(field F L m)) (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o))
      LinearStatement (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L) →
    Function.Surjective (fun x : centralizer I w L =>
      x⁻¹*((action I L w e he true (qFrobeniusEquiv F L))^m) x) := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  intro hLang
  rw [action_fixedField_power F L I w e he true m hm,powerGraph_even true m hEvenM]
  exact WeightCentralizerLangR7.linear_lang (field F L m) L I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) hLang

theorem graph_odd_power_lang (hOddM : Odd m) :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (∀ o : Orbits I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m), Even (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o) →
      letI : Finite (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) :=
        finite (field F L m) L _ (length_pos I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)
      letI : Algebra.IsAlgebraic (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=(field F L m)) (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o))
      LinearStatement (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L) →
    (∀ o : Orbits I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m), Odd (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o) →
      letI : Finite (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) :=
        finite (field F L m) L _ (length_pos I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)
      letI : Algebra.IsAlgebraic (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=(field F L m)) (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o))
      UnitaryStatement (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L) →
    Function.Surjective (fun x : centralizer I w L =>
      x⁻¹*((action I L w e he true (qFrobeniusEquiv F L))^m) x) := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  intro hEven hOdd
  rw [action_fixedField_power F L I w e he true m hm,powerGraph_odd true m hOddM]
  exact WeightCentralizerLangR7.graph_lang (field F L m) L I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) hEven hOdd

theorem special_linear_power_lang (i₀ : I) :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (∀ o : Orbits I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m),
      letI : Finite (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) :=
        finite (field F L m) L _ (length_pos I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)
      letI : Algebra.IsAlgebraic (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=(field F L m)) (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o))
      LinearStatement (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L) →
    Function.Surjective (fun x : specialCentralizer I w L =>
      x⁻¹*((specialAction I w L e he false (qFrobeniusEquiv F L))^m) x) := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  intro hLang
  rw [specialAction_fixedField_power F L I w e he false m hm,powerGraph_false]
  exact SpecialWeightCentralizerLangR7.linear_lang (field F L m) L I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) i₀ hLang

theorem special_graph_even_power_lang (i₀ : I) (hEvenM : Even m) :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (∀ o : Orbits I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m),
      letI : Finite (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) :=
        finite (field F L m) L _ (length_pos I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)
      letI : Algebra.IsAlgebraic (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=(field F L m)) (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o))
      LinearStatement (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L) →
    Function.Surjective (fun x : specialCentralizer I w L =>
      x⁻¹*((specialAction I w L e he true (qFrobeniusEquiv F L))^m) x) := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  intro hLang
  rw [specialAction_fixedField_power F L I w e he true m hm,powerGraph_even true m hEvenM]
  exact SpecialWeightCentralizerLangR7.linear_lang (field F L m) L I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) i₀ hLang

theorem special_graph_odd_power_lang (i₀ : I) (hOddM : Odd m) :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (∀ o : Orbits I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m), Even (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o) →
      letI : Finite (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) :=
        finite (field F L m) L _ (length_pos I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)
      letI : Algebra.IsAlgebraic (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=(field F L m)) (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o))
      LinearStatement (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L) →
    (∀ o : Orbits I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m), Odd (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o) →
      letI : Finite (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) :=
        finite (field F L m) L _ (length_pos I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)
      letI : Algebra.IsAlgebraic (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=(field F L m)) (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o))
      UnitaryStatement (field (field F L m) L (length I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) o)) L) →
    Function.Surjective (fun x : specialCentralizer I w L =>
      x⁻¹*((specialAction I w L e he true (qFrobeniusEquiv F L))^m) x) := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  intro hEven hOdd
  rw [specialAction_fixedField_power F L I w e he true m hm,powerGraph_odd true m hOddM]
  exact SpecialWeightCentralizerLangR7.graph_lang (field F L m) L I w (e^m) (WeightFiberCycleR6.power_preserves I w e he m) i₀ hEven hOdd

end Feit.WeightCentralizerPowerLangR7
