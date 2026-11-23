import Feit.MatrixGraphFrobeniusRootsR6
import Feit.FiniteClassicalLangStatementR6

/-! Exact comparison with the original finite-field q-Frobenius actions.
The source cardinal datum q=p^f stays explicit; all matrix root identities
are derived, without any Lang or Steinberg-map input. -/
noncomputable section
namespace Feit.MatrixFrobeniusFiniteFieldR6
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem qFrobenius_eq_iterate (f : ℕ) (hq : Nat.card F=p^f) :
    qFrobeniusEquiv F L=iterateFrobeniusEquiv L p f := by
  apply RingEquiv.ext
  intro x
  rw [qFrobeniusEquiv_apply,iterateFrobeniusEquiv_def,hq]

theorem coefficient_eq_linear (f : ℕ) (hq : Nat.card F=p^f) (n : ℕ) :
    coefficientFrobenius (Fin n) L p f=linearFrobenius F L n := by
  unfold coefficientFrobenius linearFrobenius
  rw [qFrobenius_eq_iterate F L p f hq]

theorem unitaryRoot_eq_unitary (f : ℕ) (hq : Nat.card F=p^f) (n : ℕ) :
    unitaryRoot (Fin n) L p f=unitaryFrobenius F L n := by
  unfold unitaryRoot unitaryFrobenius
  rw [←coefficient_eq_linear F L p f hq n]
  rfl

theorem linearRoot_power_q (f : ℕ) (hq : Nat.card F=p^f) (n d k r : ℕ)
    (he : Even (d*r)) (hkr : k*r=f) :
    (linearRoot (Fin n) L p d k)^r=linearFrobenius F L n := by
  rw [linearRoot_power (Fin n) L p d k r f he hkr]
  exact coefficient_eq_linear F L p f hq n

theorem unitaryRoot_power_q (f : ℕ) (hq : Nat.card F=p^f) (n k r : ℕ)
    (hr : Odd r) (hkr : k*r=f) :
    (unitaryRoot (Fin n) L p k)^r=unitaryFrobenius F L n := by
  rw [unitaryRoot_power (Fin n) L p k r f hr hkr]
  exact unitaryRoot_eq_unitary F L p f hq n

theorem linear_from_subgroup_q (f : ℕ) (hf : 0<f) (hq : Nat.card F=p^f) (n : ℕ)
    (E : Subgroup (LinearGraphFieldWordsR6.Outer f)) (hno : LinearGraphFieldWordsR6.graph f∉E) :
    ∃ d k r : ℕ, d≤1 ∧ 0<k ∧ 0<r ∧ k∣f ∧ r=f/k ∧
      E=Subgroup.zpowers (LinearGraphFieldWordsR6.word f d k) ∧
      (linearRoot (Fin n) L p d k)^r=linearFrobenius F L n := by
  obtain ⟨d,k,r,hd,hk,hr,hkd,hfr,hE,hpow⟩ :=
    linear_from_subgroup (Fin n) L p f hf E hno
  exact ⟨d,k,r,hd,hk,hr,hkd,hfr,hE,hpow.trans (coefficient_eq_linear F L p f hq n)⟩

theorem unitary_from_subgroup_q (f : ℕ) (hf : 0<f) (hq : Nat.card F=p^f) (n : ℕ)
    (E : Subgroup (UnitaryNoGraphOrderR6.Outer f)) (hno : UnitaryNoGraphOrderR6.graph f∉E) :
    ∃ k r : ℕ, 0<k ∧ 0<r ∧ Odd r ∧ r∣f ∧ k=f/r ∧
      E=Subgroup.zpowers (UnitaryNoGraphOrderR6.field f^(k*(r+1))) ∧
      (unitaryRoot (Fin n) L p k)^r=unitaryFrobenius F L n := by
  obtain ⟨k,r,hk,hr,ho,hrd,hkfr,hE,hpow⟩ :=
    unitary_from_subgroup (Fin n) L p f hf E hno
  exact ⟨k,r,hk,hr,ho,hrd,hkfr,hE,hpow.trans (unitaryRoot_eq_unitary F L p f hq n)⟩

end Feit.MatrixFrobeniusFiniteFieldR6