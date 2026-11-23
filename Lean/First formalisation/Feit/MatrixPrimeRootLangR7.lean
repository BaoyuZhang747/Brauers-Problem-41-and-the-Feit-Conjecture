import Feit.MatrixFrobeniusFiniteFieldR6
import Feit.FiniteFixedFieldCycleLangR6

/-! Actual prime-power matrix-root Lang maps use the registered universal
statement at the literal p^k-fixed subfield in the SAME closure. The finite
prime base is retained, and no arbitrary-root Lang premise is introduced. -/
noncomputable section
namespace Feit.MatrixPrimeRootLangR7
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6 MatrixFrobeniusFiniteFieldR6
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
variable (P L : Type) [Field P] [Finite P] [Field L] [IsAlgClosed L]
  [Algebra P L] [Algebra.IsAlgebraic P L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (hP : Nat.card P=p)

include hP

theorem coefficient_lang (k : ℕ) (hk : 0<k) (n : ℕ) (hn : 0<n) :
    letI : Finite (field P L k) := finite P L k hk
    letI : Algebra.IsAlgebraic (field P L k) L :=
      Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
    LinearStatement (field P L k) L → Function.Surjective
      (fun x : (Matrix (Fin n) (Fin n) L)ˣ => x⁻¹*coefficientFrobenius (Fin n) L p k x) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  have hc : Nat.card (field P L k)=p^k := by rw [card P L k hk,hP]
  rw [coefficient_eq_linear (field P L k) L p k hc n]
  exact hLang n hn

theorem unitaryRoot_lang (k : ℕ) (hk : 0<k) (n : ℕ) (hn : 0<n) :
    letI : Finite (field P L k) := finite P L k hk
    letI : Algebra.IsAlgebraic (field P L k) L :=
      Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
    UnitaryStatement (field P L k) L → Function.Surjective
      (fun x : (Matrix (Fin n) (Fin n) L)ˣ => x⁻¹*unitaryRoot (Fin n) L p k x) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  have hc : Nat.card (field P L k)=p^k := by rw [card P L k hk,hP]
  rw [unitaryRoot_eq_unitary (field P L k) L p k hc n]
  exact hLang n hn

theorem linearRoot_lang (d : ℕ) (hd : d≤1) (k : ℕ) (hk : 0<k) (n : ℕ) (hn : 0<n) :
    letI : Finite (field P L k) := finite P L k hk
    letI : Algebra.IsAlgebraic (field P L k) L :=
      Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
    (if d=0 then LinearStatement (field P L k) L else UnitaryStatement (field P L k) L) →
      Function.Surjective (fun x : (Matrix (Fin n) (Fin n) L)ˣ => x⁻¹*linearRoot (Fin n) L p d k x) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  have hc : d=0 ∨ d=1 := by omega
  rcases hc with rfl | rfl
  · simp only [ite_true] at hLang
    simpa only [linearRoot,pow_zero,one_mul] using coefficient_lang P L p hP k hk n hn hLang
  · simp only [Nat.one_ne_zero,ite_false] at hLang
    simpa only [linearRoot,pow_one,unitaryRoot] using unitaryRoot_lang P L p hP k hk n hn hLang

end Feit.MatrixPrimeRootLangR7
