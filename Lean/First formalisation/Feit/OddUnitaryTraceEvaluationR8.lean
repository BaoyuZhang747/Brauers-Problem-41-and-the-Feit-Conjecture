import Feit.OddUnitaryTraceGramR6
import Feit.OddUnitaryRegularDiagonalizationR7
import Mathlib.Algebra.BigOperators.Fin

/-! The original odd unitary trace form evaluated in the SAME closure.
The trace sum and the embedded Gram entries use the actual fixed-subfield
basis and quadratic embedding. No Gram comparison is assumed. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddUnitaryTraceEvaluationR8
open OddUnitaryTorusFieldR6 OddUnitaryTraceHermitianR6
open QuadraticFiniteFieldTraceOneR2 QuadraticScalarFrobeniusR6

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L) (r : ℕ) (hr : 0 < r)

local notation "E" => carrier F K L hquad e r

include hr in
theorem trace_sum (x : E) :
    e (Algebra.trace K E x) = ∑ j : Fin r, (x : L) ^ (Nat.card F ^ (2 * j.val)) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := F) K
  letI : Finite K := finite_extension F K hquad
  letI : Finite E := OddUnitaryTorusFieldR6.finite F K L hquad e r hr
  have hh := congrArg (FiniteFrobeniusFixedFieldR6.field K L r).subtype
    (FiniteField.algebraMap_trace_eq_sum_pow K E x)
  change e (Algebra.trace K E x) = _ at hh
  simp only [map_sum, map_pow, OddUnitaryTorusFieldR6.finrank F K L hquad e r hr,
    card_eq F K hquad, ← pow_mul] at hh
  exact hh.trans (Fin.sum_univ_eq_sum_range (fun j => (x : L) ^ (Nat.card F ^ (2 * j))) r).symm

include hr in
theorem form_sum (x y : E) :
    e (form F K L hquad e r x y) = ∑ j : Fin r,
      (x : L) ^ (Nat.card F ^ (r + 2 * j.val)) *
        (y : L) ^ (Nat.card F ^ (2 * j.val)) := by
  rw [form, trace_sum F K L hquad e r hr]
  apply Finset.sum_congr rfl
  intro j hj
  change ((conjugation F K L hquad e r x : L) * (y : L)) ^ _ = _
  rw [mul_pow, conjugation_val, ← pow_mul, ← pow_add]

theorem gram_sum (ho : Odd r) (i j : Fin r) :
    e ((OddUnitaryTraceGramR6.gram F K L hquad e r hr ho).val i j) =
      ∑ s : Fin r,
        ((basis F K L hquad e r hr i : E) : L) ^ (Nat.card F ^ (r + 2 * s.val)) *
        ((basis F K L hquad e r hr j : E) : L) ^ (Nat.card F ^ (2 * s.val)) := by
  rw [OddUnitaryTraceGramR6.gram_entry]
  exact form_sum F K L hquad e r hr _ _

theorem regular_entry (i j : Fin r) :
    (OddUnitaryRegularDiagonalizationR7.regularConjugator F K L hquad e r hr).val i j =
      ((basis F K L hquad e r hr j : E) : L) ^ (Nat.card F ^ (2 * i.val)) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := F) K
  letI : Finite K := finite_extension F K hquad
  change (FiniteFrobeniusRegularDiagonalizationR7.conjugator K L r hr).val i j =
    ((FiniteFrobeniusFixedFieldR6.basis K L r hr j : FiniteFrobeniusFixedFieldR6.field K L r) : L) ^ _
  rw [FiniteFrobeniusRegularDiagonalizationR7.conjugator_entry, card_eq F K hquad, ← pow_mul]

end Feit.OddUnitaryTraceEvaluationR8
