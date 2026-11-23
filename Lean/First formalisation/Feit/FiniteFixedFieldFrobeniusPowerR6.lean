import Feit.FiniteFrobeniusFixedFieldR6
import Feit.WeightCentralizerQFrobeniusR6
import Feit.FiniteClassicalLangStatementR6

/-! Cycle powers of the actual standard matrix Frobenius are standard
Frobenius over the SAME literal finite fixed subfield inside L. Both the
coefficient field cardinality and graph parity are retained. No Lang
surjectivity statement or new finite field is assumed. -/

noncomputable section
namespace Feit.FiniteFixedFieldFrobeniusPowerR6
open Matrix MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem fixedField_frobenius (r : ℕ) (hr : 0<r) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    ∀ x : L,qFrobeniusEquiv (field F L r) L x=(frobenius F L^r) x := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  intro x
  rw [qFrobeniusEquiv_apply,card F L r hr,frobenius_pow_apply]

theorem linear_power (r : ℕ) (hr : 0<r) (n : ℕ) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    (linearFrobenius F L n)^r=linearFrobenius (field F L r) L n := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  apply MulEquiv.ext
  intro g
  apply Units.ext
  ext i j
  change (((coefficients (qFrobeniusEquiv F L))^r) g).val i j=
    qFrobeniusEquiv (field F L r) L (g.val i j)
  rw [WeightCentralizerQFrobeniusR6.coefficient_power_entry,
    qFrobeniusEquiv_apply,card F L r hr]

theorem graph_even_power (n r : ℕ) (hr : Even r) :
    (inverseTranspose (I:=Fin n) (K:=L))^r=1 := by
  obtain ⟨k,rfl⟩ := hr
  rw [← two_mul,pow_mul,MatrixPrimeFrobeniusR6.graph_square,one_pow]

theorem graph_odd_power (n r : ℕ) (hr : Odd r) :
    (inverseTranspose (I:=Fin n) (K:=L))^r=inverseTranspose := by
  obtain ⟨k,rfl⟩ := hr
  rw [pow_succ,pow_mul,MatrixPrimeFrobeniusR6.graph_square,one_pow,one_mul]

theorem unitary_even_power (r : ℕ) (hr : 0<r) (he : Even r) (n : ℕ) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    (unitaryFrobenius F L n)^r=linearFrobenius (field F L r) L n := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  change (inverseTranspose*coefficients (qFrobeniusEquiv F L))^r=_
  rw [(WeightCentralizerFrobeniusPowerR6.graph_coefficients_commute
    (Fin n) L (qFrobeniusEquiv F L)).mul_pow,graph_even_power L n r he,one_mul]
  exact linear_power F L r hr n

theorem unitary_odd_power (r : ℕ) (hr : 0<r) (ho : Odd r) (n : ℕ) :
    letI : Finite (field F L r) := finite F L r hr
    letI : Algebra.IsAlgebraic (field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
    (unitaryFrobenius F L n)^r=unitaryFrobenius (field F L r) L n := by
  letI : Finite (field F L r) := finite F L r hr
  letI : Algebra.IsAlgebraic (field F L r) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
  change (inverseTranspose*coefficients (qFrobeniusEquiv F L))^r=_
  rw [(WeightCentralizerFrobeniusPowerR6.graph_coefficients_commute
    (Fin n) L (qFrobeniusEquiv F L)).mul_pow,graph_odd_power L n r ho]
  change inverseTranspose*(linearFrobenius F L n)^r=_
  rw [linear_power F L r hr n]
  rfl

end Feit.FiniteFixedFieldFrobeniusPowerR6
