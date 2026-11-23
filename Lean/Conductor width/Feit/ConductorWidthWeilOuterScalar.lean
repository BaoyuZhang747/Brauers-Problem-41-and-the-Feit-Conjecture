import Feit.ConductorWidthWeilOuterSymp
import Feit.ConductorWidthUnitaryScalar

/-! The scalar discrepancy between a norm similitude and the actual
outer graph lift. It is explicitly b_a/Frobenius(b_a), has norm one,
and is compared on the original Heisenberg automorphisms. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary ConductorWidthUnitaryHeisenberg
open QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def outerScalar (a : (ZMod q)ˣ) : normOne q :=
  ⟨Units.mk0 ((normLift q a : QuadraticField q) / frob q (normLift q a : QuadraticField q))
    (div_ne_zero (Units.ne_zero _) ((map_ne_zero (frob q)).mpr (Units.ne_zero _))), by
      apply (CenteredUnitaryScalarCentralizerR3.mem_normOneUnits
        (ZMod q) (QuadraticField q) (quadratic_degree q) _).mpr
      change frob q ((normLift q a : QuadraticField q) /
        frob q (normLift q a : QuadraticField q)) *
          ((normLift q a : QuadraticField q) / frob q (normLift q a : QuadraticField q)) = 1
      rw [map_div₀, frob_frob]
      field_simp⟩

theorem outerScalar_val (a : (ZMod q)ˣ) :
    ((outerScalar q a).val : QuadraticField q) =
      (normLift q a : QuadraticField q) / frob q (normLift q a : QuadraticField q) := rfl

theorem unitaryVector_scalar (z : normOne q) (v : Space q) :
    unitaryVector q (scalar q z) v = (z.val : QuadraticField q) • v :=
  operator_scalar q z v

theorem normSimilitude_outer (a : (ZMod q)ˣ) (h : Heisenberg q) :
    normSimilitude q a (outerAutomorphism q h) =
      unitaryAction q (scalar q (outerScalar q a))
        (outerAutomorphism q (normSimilitude q a h)) := by
  apply Heisenberg.ext
  · change (normLift q a : QuadraticField q) •
        ((outerCoefficient q : QuadraticField q) • frobeniusVector q h.vector) =
      unitaryVector q (scalar q (outerScalar q a))
        ((outerCoefficient q : QuadraticField q) •
          frobeniusVector q ((normLift q a : QuadraticField q) • h.vector))
    rw [unitaryVector_scalar]
    funext i
    change (normLift q a : QuadraticField q) *
        ((outerCoefficient q : QuadraticField q) * frob q (h.vector i)) =
      ((outerScalar q a).val : QuadraticField q) *
        ((outerCoefficient q : QuadraticField q) *
          frob q ((normLift q a : QuadraticField q) * h.vector i))
    rw [outerScalar_val, map_mul]
    field_simp
  · rfl

theorem normSimilitude_outer_conjugation (a : (ZMod q)ˣ) :
    normSimilitude q a * outerAutomorphism q * (normSimilitude q a)⁻¹ =
      unitaryAction q (scalar q (outerScalar q a)) * outerAutomorphism q := by
  apply MulEquiv.ext
  intro h
  change normSimilitude q a (outerAutomorphism q ((normSimilitude q a).symm h)) = _
  rw [normSimilitude_outer, MulEquiv.apply_symm_apply]
  rfl

end Feit.ConductorWidthWeil
