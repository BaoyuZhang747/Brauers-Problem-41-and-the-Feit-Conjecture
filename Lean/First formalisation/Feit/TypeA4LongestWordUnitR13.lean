import Feit.TypeA4LongestWordR13

/-! The same concrete type-A4 word is invertible at a nonzero parameter.
Its literal generator conjugation and fixedness use no basis or component
square formula. Rational square normalization remains separate. -/
noncomputable section
namespace Feit.TypeA4LongestWordUnitR13
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {R : Type*} [Field R]

private theorem quadratic_left (q : R) (i : Fin 4) :
    (simple q i - (algebraMap R (TypeA R 5 q) q - 1)) * simple q i =
      algebraMap R (TypeA R 5 q) q := by
  have hs : simple q i * simple q i =
      (algebraMap R (TypeA R 5 q) q - 1) * simple q i +
        algebraMap R (TypeA R 5 q) q :=
    generator_sq R (CoxeterMatrix.A 4) (fun _ => q) i
  rw [sub_mul, hs, add_sub_cancel_left]

private theorem quadratic_right (q : R) (i : Fin 4) :
    simple q i * (simple q i - (algebraMap R (TypeA R 5 q) q - 1)) =
      algebraMap R (TypeA R 5 q) q := by
  have hc : simple q i * (simple q i - (algebraMap R (TypeA R 5 q) q - 1)) =
      (simple q i - (algebraMap R (TypeA R 5 q) q - 1)) * simple q i := by
    simpa only [map_sub, map_one] using
      _root_.Algebra.mul_sub_algebraMap_commutes (simple q i) (q - 1)
  rw [hc, quadratic_left]

def simpleUnit (q : R) (hq : q ≠ 0) (i : Fin 4) : (TypeA R 5 q)ˣ where
  val := simple q i
  inv := algebraMap R (TypeA R 5 q) q⁻¹ *
    (simple q i - (algebraMap R (TypeA R 5 q) q - 1))
  val_inv := by
    rw [← mul_assoc, ← _root_.Algebra.commutes q⁻¹ (simple q i), mul_assoc,
      quadratic_right, ← map_mul, inv_mul_cancel₀ hq, map_one]
  inv_val := by
    rw [mul_assoc, quadratic_left, ← map_mul, inv_mul_cancel₀ hq, map_one]

theorem simpleUnit_val (q : R) (hq : q ≠ 0) (i : Fin 4) :
    (simpleUnit q hq i).val = simple q i := rfl

def deltaUnit (q : R) (hq : q ≠ 0) : (TypeA R 5 q)ˣ :=
  word (simpleUnit q hq) longestWord

theorem deltaUnit_val (q : R) (hq : q ≠ 0) :
    (deltaUnit q hq).val = delta q := by
  simp only [deltaUnit, delta, longestWord, word_cons, word_nil,
    Units.val_mul, Units.val_one, simpleUnit_val]

theorem deltaUnit_conjugates_simple (q : R) (hq : q ≠ 0) (i : Fin 4) :
    (deltaUnit q hq).val * simple q i * ((deltaUnit q hq)⁻¹).val =
      simple q i.rev := by
  rw [deltaUnit_val, delta_mul_simple, mul_assoc, ← deltaUnit_val q hq,
    Units.mul_inv, mul_one]

theorem map_delta_of_generators (q : R) (f : TypeA R 5 q →ₐ[R] TypeA R 5 q)
    (h : ∀ i, f (simple q i) = simple q i) : f (delta q) = delta q := by
  simp only [delta, longestWord, word_cons, word_nil, map_mul, map_one, h]

end Feit.TypeA4LongestWordUnitR13
