import Feit.ConductorWidthWeilCharacter
import Feit.SignedHermitianCoefficientRatiosR3

/-! For every nonzero prime-field multiplier, finite-field norm surjectivity
constructs a genuine Heisenberg similitude commuting with the original GU3.
The central coordinate is multiplied by that same prescribed scalar. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary ConductorWidthUnitaryHeisenberg
open QuadraticFiniteFieldTraceOneR2 SignedHermitianCoefficientRatiosR3

variable (q : ℕ) [Fact q.Prime]

theorem exists_scalar_norm (a : (ZMod q)ˣ) :
    ∃ b : (QuadraticField q)ˣ, frob q (b : QuadraticField q) * b = castF q a := by
  exact exists_norm_unit (ZMod q) (QuadraticField q) (quadratic_degree q)
    (castF q a) ((map_ne_zero (castF q)).mpr (Units.ne_zero a)) (frob_cast q a)

def normLift (a : (ZMod q)ˣ) : (QuadraticField q)ˣ := (exists_scalar_norm q a).choose

theorem normLift_property (a : (ZMod q)ˣ) :
    frob q (normLift q a : QuadraticField q) * normLift q a = castF q a :=
  (exists_scalar_norm q a).choose_spec

theorem symplectic_scaled (a : (ZMod q)ˣ) (v w : Space q) :
    symplectic q ((normLift q a : QuadraticField q) • v)
      ((normLift q a : QuadraticField q) • w) = (a : ZMod q) * symplectic q v w := by
  have he : hermitian q ((normLift q a : QuadraticField q) • v)
      ((normLift q a : QuadraticField q) • w) =
      castF q a * hermitian q v w := by
    rw [← normLift_property]
    simp only [hermitian, Pi.smul_apply, smul_eq_mul, map_mul, Fin.sum_univ_three]
    ring
  rw [symplectic_apply, he]
  change Algebra.trace (ZMod q) (QuadraticField q)
    (anti q * (castF q a * hermitian q v w)) = _
  rw [show anti q * (castF q a * hermitian q v w) =
      (a : ZMod q) • (anti q * hermitian q v w) by
    rw [Algebra.smul_def]; ring, map_smul]
  rfl

def normSimilitude (a : (ZMod q)ˣ) : MulAut (Heisenberg q) where
  toFun h := ⟨(normLift q a : QuadraticField q) • h.vector, (a : ZMod q) * h.scalar⟩
  invFun h := ⟨((normLift q a)⁻¹ : (QuadraticField q)ˣ) • h.vector,
    ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * h.scalar⟩
  left_inv h := by
    apply Heisenberg.ext
    · change ((normLift q a)⁻¹ : (QuadraticField q)ˣ) •
        ((normLift q a : QuadraticField q) • h.vector) = h.vector
      simp only [Units.smul_def, smul_smul, Units.inv_mul, one_smul]
    · simp only [← mul_assoc, Units.inv_mul, one_mul]
  right_inv h := by
    apply Heisenberg.ext
    · change (normLift q a : QuadraticField q) •
        (((normLift q a)⁻¹ : (QuadraticField q)ˣ) • h.vector) = h.vector
      simp only [Units.smul_def, smul_smul, Units.mul_inv, one_smul]
    · simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_mul' h k := by
    apply Heisenberg.ext
    · exact smul_add _ _ _
    · change (a : ZMod q) * (h.scalar + k.scalar + symplectic q h.vector k.vector / 2) =
        (a : ZMod q) * h.scalar + (a : ZMod q) * k.scalar +
          symplectic q ((normLift q a : QuadraticField q) • h.vector)
            ((normLift q a : QuadraticField q) • k.vector) / 2
      rw [symplectic_scaled]
      ring

theorem normSimilitude_vector (a : (ZMod q)ˣ) (h : Heisenberg q) :
    (normSimilitude q a h).vector = (normLift q a : QuadraticField q) • h.vector := rfl
theorem normSimilitude_scalar (a : (ZMod q)ˣ) (h : Heisenberg q) :
    (normSimilitude q a h).scalar = (a : ZMod q) * h.scalar := rfl

theorem normSimilitude_centre (a : (ZMod q)ˣ) (z : ZMod q) :
    normSimilitude q a (centre q (Multiplicative.ofAdd z)) =
      centre q (Multiplicative.ofAdd ((a : ZMod q) * z)) := by
  apply Heisenberg.ext
  · exact smul_zero _
  · rfl

theorem normSimilitude_mem_central (a : (ZMod q)ˣ) (h : Heisenberg q) :
    normSimilitude q a h ∈ central q ↔ h ∈ central q := by
  change (normLift q a : QuadraticField q) • h.vector = 0 ↔ h.vector = 0
  exact smul_eq_zero_iff_right (Units.ne_zero _)

theorem normSimilitude_unitary (a : (ZMod q)ˣ) (g : GU3 q) (h : Heisenberg q) :
    normSimilitude q a (unitaryAction q g h) = unitaryAction q g (normSimilitude q a h) := by
  apply Heisenberg.ext
  · change (normLift q a : QuadraticField q) • g.val.val.mulVec h.vector =
      g.val.val.mulVec ((normLift q a : QuadraticField q) • h.vector)
    exact (g.val.val.mulVecLin.map_smul _ _).symm
  · rfl

end Feit.ConductorWidthWeil
