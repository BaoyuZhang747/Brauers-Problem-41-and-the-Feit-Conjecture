import Feit.WeightCentralizerFrobeniusPowerR6
import Feit.FiniteFieldFixedMatricesR3

/-! Concrete q-Frobenius on the same equality-weight matrix centralizer.
The permutation/optional graph action has a positive even power equal to
pure coefficient Frobenius, with literal entries and inverse entries.
This is a finite-power calculation, not a Lang-surjectivity assertion. -/

noncomputable section
namespace Feit.WeightCentralizerQFrobeniusR6
open Matrix MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3
open GeneralLinearWeightCentralizerR6 WeightCentralizerFrobeniusPowerR6

variable (I F L : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]

def qAction (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j) (b : Bool) :
    MulAut (centralizer I w L) :=
  action I L w e he b (qFrobeniusEquiv F L)

def qCoefficientAction (w : I → ℤ) : MulAut (centralizer I w L) :=
  coefficientAction I L w (qFrobeniusEquiv F L)

theorem qAction_false_entry (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (g : centralizer I w L) (i j : I) :
    (qAction I F L w e he false g).val.val i j=
      g.val.val (e.symm i) (e.symm j)^Nat.card F := by
  exact qFrobeniusEquiv_apply F L _

theorem qAction_true_entry (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (g : centralizer I w L) (i j : I) :
    (qAction I F L w e he true g).val.val i j=
      g.val.inv (e.symm j) (e.symm i)^Nat.card F := by
  exact qFrobeniusEquiv_apply F L _

theorem coefficient_power_entry (m : ℕ) (g : GeneralLinearGroup I L) (i j : I) :
    (((coefficients (qFrobeniusEquiv F L))^m) g).val i j=
      g.val i j^(Nat.card F)^m := by
  induction m with
  | zero => simp only [pow_zero, MulAut.one_apply, pow_one]
  | succ m ih =>
    rw [pow_succ']
    change qFrobeniusEquiv F L
      ((((coefficients (qFrobeniusEquiv F L))^m) g).val i j)=_
    rw [qFrobeniusEquiv_apply, ih, ← pow_mul, pow_succ]

theorem coefficient_power_inverse_entry (m : ℕ) (g : GeneralLinearGroup I L)
    (i j : I) :
    (((coefficients (qFrobeniusEquiv F L))^m) g).inv i j=
      g.inv i j^(Nat.card F)^m := by
  induction m with
  | zero => simp only [pow_zero, MulAut.one_apply, pow_one]
  | succ m ih =>
    rw [pow_succ']
    change qFrobeniusEquiv F L
      ((((coefficients (qFrobeniusEquiv F L))^m) g).inv i j)=_
    rw [qFrobeniusEquiv_apply, ih, ← pow_mul, pow_succ]

theorem qAction_evenPeriod (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j) (b : Bool) :
    (qAction I F L w e he b)^(evenPeriod I e)=
      (qCoefficientAction I F L w)^(evenPeriod I e) :=
  action_evenPeriod I L w e he b (qFrobeniusEquiv F L)

theorem qAction_power_entry (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j) (b : Bool)
    (g : centralizer I w L) (i j : I) :
    (((qAction I F L w e he b)^(evenPeriod I e)) g).val.val i j=
      g.val.val i j^(Nat.card F)^(evenPeriod I e) := by
  rw [qAction_evenPeriod]
  change (((coefficientAction I L w (qFrobeniusEquiv F L))^(evenPeriod I e)) g).val.val i j=_
  rw [coefficientAction_pow_val]
  exact coefficient_power_entry I F L _ g.val i j

theorem qAction_power_inverse_entry (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j) (b : Bool)
    (g : centralizer I w L) (i j : I) :
    (((qAction I F L w e he b)^(evenPeriod I e)) g).val.inv i j=
      g.val.inv i j^(Nat.card F)^(evenPeriod I e) := by
  rw [qAction_evenPeriod]
  change (((coefficientAction I L w (qFrobeniusEquiv F L))^(evenPeriod I e)) g).val.inv i j=_
  rw [coefficientAction_pow_val]
  exact coefficient_power_inverse_entry I F L _ g.val i j

theorem exists_positive_even_pure_power (w : I → ℤ) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j) (b : Bool) :
    ∃ m : ℕ, 0<m ∧ Even m ∧
      (qAction I F L w e he b)^m=(qCoefficientAction I F L w)^m :=
  ⟨evenPeriod I e, evenPeriod_pos I e, evenPeriod_even I e,
    qAction_evenPeriod I F L w e he b⟩

end Feit.WeightCentralizerQFrobeniusR6
