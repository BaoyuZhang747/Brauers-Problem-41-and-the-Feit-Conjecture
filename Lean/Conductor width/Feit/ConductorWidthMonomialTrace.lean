import Feit.ConductorWidthMonomialCRT
import Feit.ConductorWidthMonomialGauss
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The actual CRT product of the local trace factors

Local additive characters are obtained by composing the given global
character with the actual CRT coordinate inclusions. Their primitivity is
proved from injectivity. The factorisation is a reindexing of a finite sum,
not an assumed trace table.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

theorem addChar_finset_sum {R M J : Type*} [AddCommMonoid R] [CommMonoid M]
    (ψ : AddChar R M) (t : Finset J) (f : J → R) :
    ψ (∑ j ∈ t, f j) = ∏ j ∈ t, ψ (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih => simp [hj, AddChar.map_add_eq_mul, ih]

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  (hcop : Pairwise (Nat.Coprime on p))

def crtLocalAddChar (ψ : AddChar (ZMod (∏ i, p i)) ℂ) (i : I) :
    AddChar (ZMod (p i)) ℂ where
  toFun x := ψ ((ZMod.prodEquivPi p hcop).symm (Pi.single i x))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [Pi.single_add, map_add, AddChar.map_add_eq_mul]

theorem crtLocalAddChar_injective (ψ : AddChar (ZMod (∏ i, p i)) ℂ)
    (hψ : Function.Injective ψ) (i : I) :
    Function.Injective (crtLocalAddChar p hcop ψ i) := by
  intro x y h
  have hs := (ZMod.prodEquivPi p hcop).symm.injective (hψ h)
  simpa only [Pi.single_eq_same] using congrFun hs i

theorem crtLocalAddChar_primitive (ψ : AddChar (ZMod (∏ i, p i)) ℂ)
    (hψ : Function.Injective ψ) (i : I) :
    (crtLocalAddChar p hcop ψ i).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro a ha
  apply crtLocalAddChar_injective p hcop ψ hψ i
  simpa only [AddChar.map_zero_eq_one] using ha

theorem crtAddChar_factor (ψ : AddChar (ZMod (∏ i, p i)) ℂ)
    (a : ∀ i, ZMod (p i)) :
    ψ ((ZMod.prodEquivPi p hcop).symm a) =
      ∏ i, crtLocalAddChar p hcop ψ i (a i) := by
  have hsum : (∑ i, Pi.single i (a i)) = a := by ext i; simp
  calc
    _ = ψ ((ZMod.prodEquivPi p hcop).symm (∑ i, Pi.single i (a i))) := by rw [hsum]
    _ = _ := by rw [map_sum, addChar_finset_sum]; rfl

theorem crtAddChar_mul_unit (ψ : AddChar (ZMod (∏ i, p i)) ℂ)
    (j : ZMod (∏ i, p i)) (a : (ZMod (∏ i, p i))ˣ) :
    ψ (j * (a : ZMod (∏ i, p i))) = ∏ i, crtLocalAddChar p hcop ψ i
      (ZMod.prodEquivPi p hcop j i * (unitCRT p hcop a i : ZMod (p i))) := by
  have h := crtAddChar_factor p hcop ψ (ZMod.prodEquivPi p hcop (j * a))
  simpa only [RingEquiv.symm_apply_apply, map_mul, Pi.mul_apply,
    unitCRT_apply, reduceUnit_coe, ZMod.prodEquivPi_apply] using h

variable [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]

/-- The actual global quadratic-weighted unit sum factors into the local
unit sums used in the manuscript proof. -/
theorem crtTrace_factor (ψ : AddChar (ZMod (∏ i, p i)) ℂ)
    (bits : I → ZMod 2) (j : ZMod (∏ i, p i)) :
    (∑ a : (ZMod (∏ i, p i))ˣ,
      ψ (j * (a : ZMod (∏ i, p i))) *
        ∏ i, quadraticComplex (p i) (unitCRT p hcop a i) ^ (bits i).val) =
      ∏ i, localTraceFactor (p i) (crtLocalAddChar p hcop ψ i) (bits i)
        (ZMod.prodEquivPi p hcop j i) := by
  classical
  simp only [localTraceFactor]
  rw [Fintype.prod_sum]
  rw [← (unitCRT p hcop).toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [crtAddChar_mul_unit, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact mul_comm _ _

end Feit.ConductorWidth.Monomial
