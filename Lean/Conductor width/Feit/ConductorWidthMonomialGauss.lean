import Mathlib.NumberTheory.GaussSum
import Feit.ConductorWidthQC
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # The actual local trace factors of the monomial construction

The sums are over the units of the actual prime residue fields. Their
values are calculated by the proved finite-field Gauss-sum identities.
No character table or externally specified trace values are inputs.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

def quadraticComplex : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

@[simp] theorem quadraticComplex_apply (a : ZMod p) :
    quadraticComplex p a = (quadraticChar (ZMod p) a : ℂ) := rfl

theorem quadraticComplex_isQuadratic : (quadraticComplex p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)

theorem quadraticComplex_ne_one (hp : p ≠ 2) : quadraticComplex p ≠ 1 := by
  apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).2
  exact quadraticChar_ne_one (by simpa only [ZMod.ringChar_zmod_n] using hp)

/-- Removing the zero term is exactly passing from field elements to units. -/
theorem sum_units_of_zero {R : Type*} [Field R] [Fintype R] [DecidableEq R]
    (f : R → ℂ) (hf : f 0 = 0) :
    (∑ a : Rˣ, f a) = ∑ a : R, f a := by
  classical
  calc
    _ = ∑ a : {x : R // x ≠ 0}, f a :=
      (unitsEquivNeZero : Rˣ ≃ {x : R // x ≠ 0}).sum_comp (fun a => f a)
    _ = _ := by
      have hz : (∑ a : {x : R // ¬ x ≠ 0}, f a) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simpa only [not_not.mp a.property] using hf
      simpa only [hz, add_zero] using
        Fintype.sum_subtype_add_sum_subtype (fun x : R => x ≠ 0) f

def localTraceFactor (ψ : AddChar (ZMod p) ℂ) (b : ZMod 2) (j : ZMod p) : ℂ :=
  ∑ a : (ZMod p)ˣ, quadraticComplex p a ^ b.val * ψ (j * (a : ZMod p))

theorem localTraceFactor_eq_gaussSum (ψ : AddChar (ZMod p) ℂ)
    (b : ZMod 2) (j : ZMod p) :
    localTraceFactor p ψ b j = gaussSum (quadraticComplex p ^ b.val) (ψ.mulShift j) := by
  classical
  rw [gaussSum]
  have h := sum_units_of_zero
    (fun a : ZMod p => (quadraticComplex p ^ b.val) a * ψ.mulShift j a)
    (by rw [MulChar.map_zero, zero_mul])
  simpa only [localTraceFactor, MulChar.pow_apply_coe, AddChar.mulShift_apply] using h

def quadraticGauss (ψ : AddChar (ZMod p) ℂ) : ℂ := gaussSum (quadraticComplex p) ψ

theorem quadraticGauss_ne_zero (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ)
    (hψ : ψ.IsPrimitive) : quadraticGauss p ψ ≠ 0 := by
  exact gaussSum_ne_zero_of_nontrivial (by exact_mod_cast Fintype.card_ne_zero)
    (quadraticComplex_ne_one p hp) hψ

theorem quadraticGauss_sq (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ)
    (hψ : ψ.IsPrimitive) :
    quadraticGauss p ψ ^ 2 = (quadraticChar (ZMod p) (-1) : ℂ) * p := by
  simpa only [quadraticGauss, quadraticComplex_apply, ZMod.card] using
    gaussSum_sq (quadraticComplex_ne_one p hp) (quadraticComplex_isQuadratic p) hψ

theorem localTraceFactor_zero_bit (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive)
    (j : ZMod p) :
    localTraceFactor p ψ 0 j = if j = 0 then ((p - 1 : ℕ) : ℂ) else -1 := by
  rw [localTraceFactor_eq_gaussSum]
  simp only [ZMod.val_zero, pow_zero]
  split_ifs with hj
  · subst j
    simp only [AddChar.mulShift_zero, gaussSum_one_one, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  · exact gaussSum_one_left (hψ hj)

theorem localTraceFactor_one_bit (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ)
    (j : ZMod p) :
    localTraceFactor p ψ 1 j =
      if j = 0 then 0 else quadraticComplex p j * quadraticGauss p ψ := by
  rw [localTraceFactor_eq_gaussSum]
  simp only [ZMod.val_one, Nat.one_mod, pow_one]
  split_ifs with hj
  · subst j
    rw [AddChar.mulShift_zero]
    exact gaussSum_one_right (quadraticComplex_ne_one p hp)
  · have h := gaussSum_mulShift_eq (quadraticComplex p) ψ (Units.mk0 j hj)
    simpa only [(quadraticComplex_isQuadratic p).inv, Units.val_mk0,
      quadraticGauss] using h

/-- Every nonzero selected-coordinate factor is a sign times the fixed Gauss
sum; this is the literal local support mechanism of Proposition 4.5. -/
theorem localTraceFactor_one_bit_ne_zero (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ)
    (hψ : ψ.IsPrimitive) {j : ZMod p} (hj : j ≠ 0) :
    localTraceFactor p ψ 1 j ≠ 0 := by
  rw [localTraceFactor_one_bit p hp ψ j, if_neg hj]
  apply mul_ne_zero _ (quadraticGauss_ne_zero p hp ψ hψ)
  have hsq := congrArg (fun z : ℤ => (z : ℂ))
    (quadraticChar_sq_one (F := ZMod p) hj)
  intro h
  simp only [Int.cast_pow, Int.cast_one, ← quadraticComplex_apply, h] at hsq
  norm_num at hsq

end Feit.ConductorWidth.Monomial
