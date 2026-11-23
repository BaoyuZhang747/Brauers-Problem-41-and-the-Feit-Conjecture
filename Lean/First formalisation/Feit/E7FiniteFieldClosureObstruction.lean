import Feit.E7TorusMuTwoObstruction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic

/-! The preceding obstruction on the actual algebraic closure of a finite
field. Frobenius is the genuine q-power ring endomorphism with q the field
cardinality. Its fixed-target quotient by fixed-source image is the literal
group of square-one units, of order two when the base field has odd
characteristic. No identification with an algebraic E7 carrier is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable (k : Type*) [Field k] [Fintype k]

/-- The actual q-power map on the algebraic closure, q = |k|. -/
def finiteFieldClosureFrobenius : AlgebraicClosure k →+* AlgebraicClosure k :=
  (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).toRingHom

@[simp] theorem finiteFieldClosureFrobenius_apply (x : AlgebraicClosure k) :
    finiteFieldClosureFrobenius k x = x ^ Fintype.card k := rfl

theorem finiteFieldClosureFrobenius_eq_iterate (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) (hcard : Fintype.card k = p ^ n) :
    finiteFieldClosureFrobenius k = iterateFrobenius (AlgebraicClosure k) p n := by
  ext x
  change x ^ Fintype.card k = x ^ (p ^ n)
  rw [hcard]

/-- Base-field-valued character points embed into the actual fixed points. -/
theorem finiteFieldPoint_fixed {X : Type*} [AddCommGroup X]
    (t : X →+ Additive kˣ) :
    fieldPointMap (finiteFieldClosureFrobenius k)
      (fieldPointMap (algebraMap k (AlgebraicClosure k)) t) =
        fieldPointMap (algebraMap k (AlgebraicClosure k)) t := by
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  change (algebraMap k (AlgebraicClosure k) ((t x).toMul : k)) ^ Fintype.card k =
    algebraMap k (AlgebraicClosure k) ((t x).toMul : k)
  rw [← map_pow, FiniteField.pow_card]

def finiteFieldClosureFixedQuotientMuTwoEquiv :
    characterFixedPoints (finiteFieldClosureFrobenius k) ECharacter ⧸
      (fixedCharacterPointMap (finiteFieldClosureFrobenius k)).range ≃+
        Additive (muTwoUnits (AlgebraicClosure k)) := by
  apply Classical.choice
  obtain ⟨p, hp, n, hprime, hcard⟩ := FiniteField.card' k
  letI : CharP k p := hp
  letI : Fact p.Prime := ⟨hprime⟩
  rw [finiteFieldClosureFrobenius_eq_iterate k p n hcard]
  exact ⟨frobeniusFixedQuotientMuTwoEquiv (AlgebraicClosure k) p n n.pos⟩

theorem finiteFieldClosure_fixed_quotient_card (h2 : (2 : k) ≠ 0) :
    Nat.card (characterFixedPoints (finiteFieldClosureFrobenius k) ECharacter ⧸
      (fixedCharacterPointMap (finiteFieldClosureFrobenius k)).range) = 2 := by
  have h2' : (2 : AlgebraicClosure k) ≠ 0 := by
    intro h
    apply h2
    apply (algebraMap k (AlgebraicClosure k)).injective
    simpa only [map_ofNat, map_zero] using h
  rw [Nat.card_congr (finiteFieldClosureFixedQuotientMuTwoEquiv k).toEquiv,
    ← Nat.card_congr (kernelMuTwoEquiv (AlgebraicClosure k)).toEquiv]
  exact characterPointMap_kernel_card (AlgebraicClosure k) h2'

theorem finiteFieldClosure_fixed_map_not_surjective (h2 : (2 : k) ≠ 0) :
    ¬Function.Surjective (fixedCharacterPointMap (finiteFieldClosureFrobenius k)) := by
  intro h
  have hc := finiteFieldClosure_fixed_quotient_card k h2
  rw [AddMonoidHom.range_eq_top.mpr h] at hc
  simp at hc

end Feit.E7CoordinateLattice
