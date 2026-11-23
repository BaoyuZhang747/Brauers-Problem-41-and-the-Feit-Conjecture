import Feit.FiniteIndexPowerLangR7
import Feit.WeightBlockHolonomyLangR6
import Feit.SkewCyclicProductLangR6

/-! Actual permutation holonomy and skew-cycle Lang over every finite matrix
index. The registered theorem remains at the actual cycle field E_r in SAME L.
No return permutation is assumed to be the identity. -/

noncomputable section
namespace Feit.FiniteIndexHolonomyLangR7
open Matrix FiniteIndexPowerLangR7 WeightCentralizerSemilinearR6
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
open FiniteFieldFixedMatricesR3 SkewCyclicProductLangR6

section Holonomy
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem terminal_lang_of_power (e : Equiv.Perm I)
    (φ : MulAut (GeneralLinearGroup I L)) (r : ℕ)
    (hLang : Function.Surjective (fun g : GeneralLinearGroup I L => g⁻¹*(φ^r) g)) :
    Function.Surjective (fun g : GeneralLinearGroup I L =>
      g⁻¹*terminalAction φ (reindex I L e) r g) :=
  WeightBlockHolonomyLangR6.reindex_comp_surjective I L e (φ^r) hLang

theorem cycle_lang_of_power (e : Equiv.Perm I)
    (φ : MulAut (GeneralLinearGroup I L)) (r : ℕ) (hr : 0<r)
    (hLang : Function.Surjective (fun g : GeneralLinearGroup I L => g⁻¹*(φ^r) g)) :
    Function.Surjective (fun x : Fin r → GeneralLinearGroup I L =>
      x⁻¹*skewCyclicAction φ (reindex I L e) r x) :=
  lang_surjective φ (reindex I L e) r hr
    (terminal_lang_of_power I L e φ r hLang)
end Holonomy

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

theorem linear_terminal_lang (e : Equiv.Perm I) (r : ℕ) (hr : 0<r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun g : GeneralLinearGroup I L => g⁻¹*terminalAction
        (matrixAction I L false (qFrobeniusEquiv F L)) (reindex I L e) r g) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply terminal_lang_of_power I L e
    (matrixAction I L false (qFrobeniusEquiv F L)) r
  exact FiniteIndexPowerLangR7.linear_power_lang F L I r hr hLang

theorem linear_cycle_lang (e : Equiv.Perm I) (r : ℕ) (hr : 0<r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun x : Fin r → GeneralLinearGroup I L => x⁻¹*skewCyclicAction
        (matrixAction I L false (qFrobeniusEquiv F L)) (reindex I L e) r x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply cycle_lang_of_power I L e
    (matrixAction I L false (qFrobeniusEquiv F L)) r hr
  exact FiniteIndexPowerLangR7.linear_power_lang F L I r hr hLang

theorem unitary_even_terminal_lang (e : Equiv.Perm I) (r : ℕ) (hr : 0<r) (he : Even r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun g : GeneralLinearGroup I L => g⁻¹*terminalAction
        (matrixAction I L true (qFrobeniusEquiv F L)) (reindex I L e) r g) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply terminal_lang_of_power I L e
    (matrixAction I L true (qFrobeniusEquiv F L)) r
  exact FiniteIndexPowerLangR7.unitary_even_power_lang F L I r hr he hLang

theorem unitary_even_cycle_lang (e : Equiv.Perm I) (r : ℕ) (hr : 0<r) (he : Even r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun x : Fin r → GeneralLinearGroup I L => x⁻¹*skewCyclicAction
        (matrixAction I L true (qFrobeniusEquiv F L)) (reindex I L e) r x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply cycle_lang_of_power I L e
    (matrixAction I L true (qFrobeniusEquiv F L)) r hr
  exact FiniteIndexPowerLangR7.unitary_even_power_lang F L I r hr he hLang

theorem unitary_odd_terminal_lang (e : Equiv.Perm I) (r : ℕ) (hr : 0<r) (ho : Odd r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    UnitaryStatement (field F L r) L → Function.Surjective
      (fun g : GeneralLinearGroup I L => g⁻¹*terminalAction
        (matrixAction I L true (qFrobeniusEquiv F L)) (reindex I L e) r g) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply terminal_lang_of_power I L e
    (matrixAction I L true (qFrobeniusEquiv F L)) r
  exact FiniteIndexPowerLangR7.unitary_odd_power_lang F L I r hr ho hLang

theorem unitary_odd_cycle_lang (e : Equiv.Perm I) (r : ℕ) (hr : 0<r) (ho : Odd r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    UnitaryStatement (field F L r) L → Function.Surjective
      (fun x : Fin r → GeneralLinearGroup I L => x⁻¹*skewCyclicAction
        (matrixAction I L true (qFrobeniusEquiv F L)) (reindex I L e) r x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply cycle_lang_of_power I L e
    (matrixAction I L true (qFrobeniusEquiv F L)) r hr
  exact FiniteIndexPowerLangR7.unitary_odd_power_lang F L I r hr ho hLang

end Feit.FiniteIndexHolonomyLangR7
