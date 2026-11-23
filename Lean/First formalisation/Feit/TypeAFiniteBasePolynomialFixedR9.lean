import Feit.TypeAPolynomialFixedFiniteR9
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Algebraic.Integral

/-! The literal finite base F supplies algebraicity over the prime field.
This removes the auxiliary cardinality-p hypothesis from the polynomial
fixed-group implications without changing the given F-algebra structure. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAFiniteBasePolynomialFixedR9
open Matrix LangFixedTransporterR3
variable (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] (p : ℕ) [Fact p.Prime] [CharP L p]

include F in
/-- Algebraicity over the actual prime field is derived through the SAME F. -/
theorem prime_algebraic [Algebra (ZMod p) L] : Algebra.IsAlgebraic (ZMod p) L := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  letI : Module.Finite (ZMod p) F := Module.Finite.of_finite
  letI : Algebra.IsAlgebraic (ZMod p) F := inferInstance
  exact Algebra.IsAlgebraic.trans (ZMod p) F L

variable [IsAlgClosed L] (J I : Type) [Finite J] [Fintype I] [DecidableEq I]

include F in
theorem primal_finite (a : MulAut (J → GeneralLinearGroup I L))
    (u : (J → GeneralLinearGroup I L) → (J → GeneralLinearGroup I L))
    (hsquare : ∀g, a g=u g) (m t : ℕ) (ht : 0<t)
    (hpoly : ∀g, u^[m] g=fun j=>GeneralLinearGroup.map
      (SpecialLinearPolynomialActionsR8.scalarPower L p t L) (g j)) :
    Finite (fixedSubgroup a) := by
  letI : Algebra (ZMod p) L := ZMod.algebra L p
  letI : Algebra.IsAlgebraic (ZMod p) L := prime_algebraic F L p
  exact TypeAPolynomialFixedFiniteR9.primal_finite L I p (ZMod p)
    (by simp only [Nat.card_eq_fintype_card,ZMod.card]) J a u hsquare m t ht hpoly

include F in
theorem dual_finite (a : MulAut (J → ProjGenLinGroup I L))
    (u : (J → GeneralLinearGroup I L) → (J → GeneralLinearGroup I L))
    (hsquare : ∀g, a (fun j=>ProjGenLinGroup.mk (g j))=fun j=>ProjGenLinGroup.mk (u g j))
    (m t : ℕ) (ht : 0<t)
    (hpoly : ∀g, u^[m] g=fun j=>GeneralLinearGroup.map
      (SpecialLinearPolynomialActionsR8.scalarPower L p t L) (g j)) :
    Finite (fixedSubgroup a) := by
  letI : Algebra (ZMod p) L := ZMod.algebra L p
  letI : Algebra.IsAlgebraic (ZMod p) L := prime_algebraic F L p
  exact TypeAPolynomialFixedFiniteR9.dual_finite L I p (ZMod p)
    (by simp only [Nat.card_eq_fintype_card,ZMod.card]) J a u hsquare m t ht hpoly

end Feit.TypeAFiniteBasePolynomialFixedR9
