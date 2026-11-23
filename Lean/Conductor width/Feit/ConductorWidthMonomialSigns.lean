import Feit.ConductorWidthCode
import Feit.ConductorWidthQC
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The literal quadratic sign characters of the monomial construction

For a prime divisor `p` of `m`, reduction on units followed by Mathlib's
quadratic character gives a homomorphism to the complex square roots of one.
The signs belonging to a binary codeword are the product of these characters
to its actual coordinate values. Addition of codewords gives multiplication
of sign characters.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

abbrev QuadraticSigns := rootsOfUnity 2 ℂ

/-- The actual quadratic character on the units of the prime residue field,
with its integral values embedded in the complex square roots of one. -/
def quadraticUnitCharacter (p : ℕ) [Fact p.Prime] :
    (ZMod p)ˣ →* QuadraticSigns where
  toFun a := rootsOfUnity.mkOfPowEq (quadraticChar (ZMod p) (a : ZMod p) : ℂ) (by
    have h := congrArg (fun z : ℤ => (z : ℂ))
      (quadraticChar_sq_one (F := ZMod p) (Units.ne_zero a))
    simpa only [Int.cast_pow, Int.cast_one] using h)
  map_one' := by
    apply rootsOfUnity.coe_injective
    change (quadraticChar (ZMod p) (1 : ZMod p) : ℂ) = 1
    simp only [map_one, Int.cast_one]
  map_mul' a b := by
    apply rootsOfUnity.coe_injective
    change (quadraticChar (ZMod p) ((a : ZMod p) * (b : ZMod p)) : ℂ) =
      (quadraticChar (ZMod p) (a : ZMod p) : ℂ) *
        (quadraticChar (ZMod p) (b : ZMod p) : ℂ)
    rw [map_mul, Int.cast_mul]

@[simp] theorem quadraticUnitCharacter_coe (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) :
    ((quadraticUnitCharacter p a : ℂˣ) : ℂ) =
      (quadraticChar (ZMod p) (a : ZMod p) : ℂ) := rfl

/-- At an odd prime, this sign character has the value minus one on an
actual unit. -/
theorem quadraticUnitCharacter_exists_neg_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a : (ZMod p)ˣ, ((quadraticUnitCharacter p a : ℂˣ) : ℂ) = -1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod p)
    (by simpa only [ZMod.ringChar_zmod_n] using hp)
  exact ⟨a, by simp only [quadraticUnitCharacter_coe, ha, Int.cast_neg, Int.cast_one]⟩

/-- The residue map on actual unit groups for a divisor of the modulus. -/
def reduceUnit {p m : ℕ} (h : p ∣ m) : (ZMod m)ˣ →* (ZMod p)ˣ :=
  Units.map (ZMod.castHom h (ZMod p)).toMonoidHom

@[simp] theorem reduceUnit_coe {p m : ℕ} (h : p ∣ m) (a : (ZMod m)ˣ) :
    (reduceUnit h a : ZMod p) = ZMod.castHom h (ZMod p) (a : ZMod m) := rfl

/-- The quadratic sign at one prime coordinate of the original unit group. -/
def coordinateQuadraticCharacter {m : ℕ} (p : ℕ) (hp : p.Prime) (h : p ∣ m) :
    (ZMod m)ˣ →* QuadraticSigns := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (quadraticUnitCharacter p).comp (reduceUnit h)

/-- Binary coordinate addition is exponent addition on any sign. -/
theorem quadraticSign_pow_add (r : QuadraticSigns) (x y : ZMod 2) :
    r ^ (x + y).val = r ^ x.val * r ^ y.val := by
  have hr : r ^ 2 = (1 : QuadraticSigns) := by
    apply Subtype.ext
    exact r.property
  rw [ZMod.val_add, ← pow_eq_pow_mod (x.val + y.val) hr, pow_add]

variable {I : Type*} [Fintype I] {m : ℕ}
  (p : I → ℕ) (hp : ∀ i, (p i).Prime) (hpm : ∀ i, p i ∣ m)
  (B : Submodule Code.F₂ (I → Code.F₂))

/-- The sign belonging to the given binary codeword, as a character of the
actual units modulo `m`. -/
def codeSignCharacter (s : B) : (ZMod m)ˣ →* QuadraticSigns where
  toFun a := ∏ i, coordinateQuadraticCharacter (p i) (hp i) (hpm i) a ^
    ((s : I → Code.F₂) i).val
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, mul_pow, Finset.prod_mul_distrib]

@[simp] theorem codeSignCharacter_apply (s : B) (a : (ZMod m)ˣ) :
    codeSignCharacter p hp hpm B s a =
      ∏ i, coordinateQuadraticCharacter (p i) (hp i) (hpm i) a ^
        ((s : I → Code.F₂) i).val := rfl

/-- The code's additive group maps to the multiplicative group of quadratic
sign characters. Both the codeword and residue-unit arguments are retained. -/
def codeSigns : Multiplicative B →* ((ZMod m)ˣ →* QuadraticSigns) where
  toFun s := codeSignCharacter p hp hpm B s.toAdd
  map_one' := by
    ext a
    simp [codeSignCharacter]
  map_mul' s t := by
    apply MonoidHom.ext
    intro a
    change (∏ i, coordinateQuadraticCharacter (p i) (hp i) (hpm i) a ^
        ((((s * t).toAdd : B) : I → Code.F₂) i).val) =
      (∏ i, coordinateQuadraticCharacter (p i) (hp i) (hpm i) a ^
        ((s.toAdd : I → Code.F₂) i).val) *
      (∏ i, coordinateQuadraticCharacter (p i) (hp i) (hpm i) a ^
        ((t.toAdd : I → Code.F₂) i).val)
    have hadd : (s * t).toAdd = s.toAdd + t.toAdd := rfl
    rw [hadd]
    simp only [Submodule.coe_add, Pi.add_apply]
    simp_rw [quadraticSign_pow_add]
    exact Finset.prod_mul_distrib

@[simp] theorem codeSigns_apply (s : Multiplicative B) (a : (ZMod m)ˣ) :
    codeSigns p hp hpm B s a =
      ∏ i, coordinateQuadraticCharacter (p i) (hp i) (hpm i) a ^
        ((s.toAdd : I → Code.F₂) i).val := rfl

end Feit.ConductorWidth.Monomial
