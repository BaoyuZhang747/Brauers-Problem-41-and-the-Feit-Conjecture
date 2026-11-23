import Feit.FrobeniusFixedSubfieldR22
import Mathlib.FieldTheory.Finite.Basic

/-! The actual prime Frobenius on the canonical fourth fixed subfield has
exact order four. No separate finite field or period is an input. -/
noncomputable section
open scoped Classical
namespace Feit.FourthFixedFieldFrobeniusR23
open FrobeniusFixedSubfieldR22

private theorem frobenius_order_of_card {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hcard : Nat.card K = p ^ 4) :
    orderOf (frobeniusEquiv K p) = 4 := by
  letI : Fintype K := Fintype.ofFinite K
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  have hd : Module.finrank (ZMod p) K = 4 := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    calc
      p ^ Module.finrank (ZMod p) K = Fintype.card K := by
        simpa only [ZMod.card] using
          (Module.card_eq_pow_finrank (K := ZMod p) (V := K)).symm
      _ = p ^ 4 := by simpa only [Nat.card_eq_fintype_card] using hcard
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have hcoe : (frobeniusEquiv K p : K → K) = (f : K → K) := by
    funext x
    change x ^ p = x ^ Fintype.card (ZMod p)
    rw [ZMod.card]
  have ho : orderOf (frobeniusEquiv K p) = orderOf f := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    constructor
    · intro h
      ext x
      have hx := congrArg (fun e : K ≃+* K => e x) h
      simpa only [RingAut.coe_pow, AlgEquiv.coe_pow, RingAut.one_apply,
        AlgEquiv.one_apply, hcoe] using hx
    · intro h
      ext x
      have hx := congrArg (fun e : K ≃ₐ[ZMod p] K => e x) h
      simpa only [RingAut.coe_pow, AlgEquiv.coe_pow, RingAut.one_apply,
        AlgEquiv.one_apply, hcoe] using hx
  rw [ho, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hd]

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] [IsAlgClosed L]

local instance finiteFourth : Finite (fixedSubfield L p 4) :=
  finite_fixedSubfield L p 4 (by decide)

def primeFrobenius : fixedSubfield L p 4 ≃+* fixedSubfield L p 4 :=
  frobeniusEquiv (fixedSubfield L p 4) p

theorem primeFrobenius_apply (x : fixedSubfield L p 4) :
    primeFrobenius L p x = x ^ p := rfl

theorem primeFrobenius_order : orderOf (primeFrobenius L p) = 4 :=
  frobenius_order_of_card p (card_fixedSubfield L p 4 (by decide))

theorem primeFrobenius_pow_four : primeFrobenius L p ^ 4 = 1 := by
  simpa only [primeFrobenius_order L p] using
    (pow_orderOf_eq_one (primeFrobenius L p))

end Feit.FourthFixedFieldFrobeniusR23
