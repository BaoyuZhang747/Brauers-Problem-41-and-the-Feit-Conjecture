import Feit.FiniteFixedFieldFrobeniusPowerR6
import Feit.CyclicProductLangR6

/-! Exact cycle-power and cyclic-product Lang consequences using the registered
universal matrix Lang statement at the ACTUAL finite fixed subfield E_r of
SAME L. A statement only at the original F is never substituted for it.
Even inverse-q cycles use the linear theorem; odd cycles use the unitary one. -/

noncomputable section
namespace Feit.FiniteFixedFieldCycleLangR6
open Matrix FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
open FiniteFixedFieldFrobeniusPowerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem linear_power_lang (r : ℕ) (hr : 0<r) (n : ℕ) (hn : 0<n) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun x : GeneralLinearGroup (Fin n) L => x⁻¹*((linearFrobenius F L n)^r) x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  rw [linear_power F L r hr n]
  exact hLang n hn

theorem linear_cycle_lang (r : ℕ) (hr : 0<r) (n : ℕ) (hn : 0<n) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun x : Fin r → GeneralLinearGroup (Fin n) L =>
      x⁻¹*CyclicProductLangR6.cyclicAction (linearFrobenius F L n) r x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply CyclicProductLangR6.lang_surjective (linearFrobenius F L n) r hr
  exact linear_power_lang F L r hr n hn hLang

theorem unitary_even_power_lang (r : ℕ) (hr : 0<r) (he : Even r) (n : ℕ) (hn : 0<n) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun x : GeneralLinearGroup (Fin n) L => x⁻¹*((unitaryFrobenius F L n)^r) x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  rw [unitary_even_power F L r hr he n]
  exact hLang n hn

theorem unitary_even_cycle_lang (r : ℕ) (hr : 0<r) (he : Even r) (n : ℕ) (hn : 0<n) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun x : Fin r → GeneralLinearGroup (Fin n) L =>
      x⁻¹*CyclicProductLangR6.cyclicAction (unitaryFrobenius F L n) r x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply CyclicProductLangR6.lang_surjective (unitaryFrobenius F L n) r hr
  exact unitary_even_power_lang F L r hr he n hn hLang

theorem unitary_odd_power_lang (r : ℕ) (hr : 0<r) (ho : Odd r) (n : ℕ) (hn : 0<n) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    UnitaryStatement (field F L r) L → Function.Surjective
      (fun x : GeneralLinearGroup (Fin n) L => x⁻¹*((unitaryFrobenius F L n)^r) x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  rw [unitary_odd_power F L r hr ho n]
  exact hLang n hn

theorem unitary_odd_cycle_lang (r : ℕ) (hr : 0<r) (ho : Odd r) (n : ℕ) (hn : 0<n) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    UnitaryStatement (field F L r) L → Function.Surjective
      (fun x : Fin r → GeneralLinearGroup (Fin n) L =>
      x⁻¹*CyclicProductLangR6.cyclicAction (unitaryFrobenius F L n) r x) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply CyclicProductLangR6.lang_surjective (unitaryFrobenius F L n) r hr
  exact unitary_odd_power_lang F L r hr ho n hn hLang

end Feit.FiniteFixedFieldCycleLangR6
