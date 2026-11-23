import Feit.PrimeToRootConventionR4
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finiteness

/-! Every unit of an actual algebraic extension of a finite field belongs
to a genuine finite simple subextension. Its positive exponent and
prime-to-characteristic order are derived, not supplied as hypotheses.
No algebraic closedness or global root-convention existence is assumed. -/

noncomputable section
namespace Feit.AlgebraicFiniteFieldUnitsR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

include F

/-- The finite simple intermediate field containing this actual unit. -/
def unitField (u : Lˣ) : IntermediateField F L := IntermediateField.adjoin F {u.val}

theorem unitField_finite (u : Lˣ) : Finite (unitField F L u) := by
  let : FiniteDimensional F (unitField F L u) :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic u.val).isIntegral
  apply Nat.finite_of_card_ne_zero
  rw [Module.natCard_eq_pow_finrank (K := F)]
  exact pow_ne_zero _ (Nat.card_pos.ne')

def unitInField (u : Lˣ) : (unitField F L u)ˣ :=
  Units.mk0 ⟨u.val, IntermediateField.mem_adjoin_simple_self F u.val⟩
    (fun h => u.ne_zero (congrArg (fun x : unitField F L u => (x : L)) h))

omit [Finite F] [Algebra.IsAlgebraic F L] in
@[simp] theorem unitInField_val (u : Lˣ) : ((unitInField F L u).val : L) = u.val := rfl

theorem unit_pow_card_sub_one (u : Lˣ) : u ^ (Nat.card (unitField F L u) - 1) = 1 := by
  let := unitField_finite F L u
  let := Fintype.ofFinite (unitField F L u)
  have h := FiniteField.pow_card_sub_one_eq_one (unitInField F L u).val
    (unitInField F L u).ne_zero
  apply Units.ext
  simpa only [Fintype.card_eq_nat_card, Units.val_pow_eq_pow_val, Units.val_one,
    map_pow, map_one, IntermediateField.algebraMap_apply, unitInField_val] using
    congrArg (algebraMap (unitField F L u) L) h

theorem unit_exponent_pos (u : Lˣ) : 0 < Nat.card (unitField F L u) - 1 := by
  let := unitField_finite F L u
  exact Nat.sub_pos_of_lt Finite.one_lt_card

theorem unit_isOfFinOrder (u : Lˣ) : IsOfFinOrder u :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, unit_exponent_pos F L u, unit_pow_card_sub_one F L u⟩

theorem unit_order_pos (u : Lˣ) : 0 < orderOf u := (unit_isOfFinOrder F L u).orderOf_pos

theorem torsion_eq_top : CommGroup.torsion Lˣ = ⊤ := by
  apply CommGroup.torsion_eq_top_iff.mpr
  exact unit_isOfFinOrder F L

variable (p : ℕ) [Fact p.Prime] [CharP L p]

theorem unit_exponent_coprime (u : Lˣ) :
    (Nat.card (unitField F L u) - 1).Coprime p := by
  let := unitField_finite F L u
  have hcard : (Nat.card (unitField F L u) : L) = 0 :=
    ScalarTorusCardinalityR3.card_cast_zero L (unitField F L u)
  have hn : ((Nat.card (unitField F L u) - 1 : ℕ) : L) ≠ 0 := by
    rw [Nat.cast_sub (Nat.le_of_lt Finite.one_lt_card), Nat.cast_one, hcard, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  apply Nat.Coprime.symm
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  exact fun h => hn ((CharP.cast_eq_zero_iff L p _).mpr h)

theorem unit_order_coprime (u : Lˣ) : (orderOf u).Coprime p :=
  (unit_exponent_coprime F L p u).of_dvd_left
    (orderOf_dvd_of_pow_eq_one (unit_pow_card_sub_one F L u))

theorem mem_primeToRoots (u : Lˣ) : u ∈ PrimeToRootConventionR4.primeToRoots p Lˣ :=
  ⟨_, unit_exponent_pos F L u, unit_exponent_coprime F L p u,
    unit_pow_card_sub_one F L u⟩

theorem primeToRoots_eq_top : PrimeToRootConventionR4.primeToRoots p Lˣ = ⊤ := by
  apply (PrimeToRootConventionR4.primeToRoots p Lˣ).eq_top_iff'.mpr
  exact mem_primeToRoots F L p

end Feit.AlgebraicFiniteFieldUnitsR5
