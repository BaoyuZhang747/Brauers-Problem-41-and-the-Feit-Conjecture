import Feit.FiniteFixedFieldCycleLangR6

/-! Exact finite-index transport of the registered cycle-field Lang instances.
The base field is the literal E_r inside the same L. Matrix reindexing is an
actual coefficient- and graph-equivariant equivalence, including its powers. -/

noncomputable section
namespace Feit.FiniteIndexPowerLangR7
open Matrix MatrixGraphFrobeniusR3 WeightCentralizerFrobeniusPowerR6
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6

section Reindex
variable (I J L : Type*) [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Field L]

def matrixAction (graph : Bool) (f : L ≃+* L) : MulAut (GeneralLinearGroup I L) :=
  optionalGraph I L graph * coefficients f

def matrixEquiv (e : I ≃ J) : GeneralLinearGroup I L ≃* GeneralLinearGroup J L :=
  Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv

theorem action_reindex (e : I ≃ J) (graph : Bool) (f : L ≃+* L)
    (g : GeneralLinearGroup I L) :
    matrixAction J L graph f (matrixEquiv I J L e g)=
      matrixEquiv I J L e (matrixAction I L graph f g) := by
  apply Units.ext
  cases graph <;> rfl

theorem power_reindex (e : I ≃ J) (graph : Bool) (f : L ≃+* L)
    (r : ℕ) (g : GeneralLinearGroup I L) :
    ((matrixAction J L graph f)^r) (matrixEquiv I J L e g)=
      matrixEquiv I J L e (((matrixAction I L graph f)^r) g) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ']
    change matrixAction J L graph f
      (((matrixAction J L graph f)^r) (matrixEquiv I J L e g))=
      matrixEquiv I J L e (matrixAction I L graph f (((matrixAction I L graph f)^r) g))
    rw [ih,action_reindex]

theorem power_lang_of_reindex (e : I ≃ J) (graph : Bool) (f : L ≃+* L)
    (r : ℕ)
    (hLang : Function.Surjective
      (fun g : GeneralLinearGroup I L => g⁻¹*((matrixAction I L graph f)^r) g)) :
    Function.Surjective
      (fun g : GeneralLinearGroup J L => g⁻¹*((matrixAction J L graph f)^r) g) :=
  LangFixedTransporterR3.lang_surjective_of_equivariant_equiv
    ((matrixAction J L graph f)^r) ((matrixAction I L graph f)^r)
    (matrixEquiv I J L e) (power_reindex I J L e graph f r) hLang
end Reindex

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

open FiniteFieldFixedMatricesR3

theorem linear_power_lang (r : ℕ) (hr : 0<r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun g : GeneralLinearGroup I L =>
        g⁻¹*((matrixAction I L false (qFrobeniusEquiv F L))^r) g) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply power_lang_of_reindex (Fin (Fintype.card I)) I L
    (Fintype.equivFin I).symm false (qFrobeniusEquiv F L) r
  exact FiniteFixedFieldCycleLangR6.linear_power_lang F L r hr
    (Fintype.card I) Fintype.card_pos hLang

theorem unitary_even_power_lang (r : ℕ) (hr : 0<r) (he : Even r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    LinearStatement (field F L r) L → Function.Surjective
      (fun g : GeneralLinearGroup I L =>
        g⁻¹*((matrixAction I L true (qFrobeniusEquiv F L))^r) g) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply power_lang_of_reindex (Fin (Fintype.card I)) I L
    (Fintype.equivFin I).symm true (qFrobeniusEquiv F L) r
  exact FiniteFixedFieldCycleLangR6.unitary_even_power_lang F L r hr he
    (Fintype.card I) Fintype.card_pos hLang

theorem unitary_odd_power_lang (r : ℕ) (hr : 0<r) (ho : Odd r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    UnitaryStatement (field F L r) L → Function.Surjective
      (fun g : GeneralLinearGroup I L =>
        g⁻¹*((matrixAction I L true (qFrobeniusEquiv F L))^r) g) := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro hLang
  apply power_lang_of_reindex (Fin (Fintype.card I)) I L
    (Fintype.equivFin I).symm true (qFrobeniusEquiv F L) r
  exact FiniteFixedFieldCycleLangR6.unitary_odd_power_lang F L r hr ho
    (Fintype.card I) Fintype.card_pos hLang

end Feit.FiniteIndexPowerLangR7
