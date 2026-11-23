import Feit.EvenDOuterTrialityRootCertificateR44
import Feit.EvenDTrialityToralNormObstructionR44

/-! Connect the actual character-lattice coordinates to the checked D4
outer-triality matrix. The source supplies an injective coordinate map and
the literal twice-action equation, not a desired nonzero norm or parabolic.
The same fixed regular parameter excludes zero norm, and the finite
certificate then produces a regular fixed integral vector. Interpretation
of that vector in the adjoint cocharacter lattice and the cocharacter-to-
parabolic construction remain the precise standard geometric input. -/

set_option Elab.async false
namespace Feit.EvenDTrialityToralLatticeBindingR44
open EvenDOuterTrialityRootCertificateR44
open scoped BigOperators

abbrev QMat := Matrix (Fin 4) (Fin 4) ℚ
abbrev QVec := Fin 4 → ℚ
def castMatrix : Mat →+* QMat := (Int.castRingHom ℚ).mapMatrix

variable {L : Type} [AddCommGroup L]
  (A : Mat) (a : L →+ L) (e : L →+ QVec)
  (hact : ∀ l, (castMatrix A).mulVec (e l) = 2 • e (a l))

include hact in
theorem norm_on_lattice (l : L) :
    (castMatrix (normNumerator A)).mulVec (e l) =
      4 • e (l + a l + a (a l)) := by
  simp only [normNumerator, map_add, map_nsmul, map_one, map_mul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hact, Matrix.mulVec_smul, hact]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  ring

include hact in
theorem zero_matrix_norm_on_lattice (he : Function.Injective e)
    (hzero : normNumerator A = 0) (l : L) : l + a l + a (a l) = 0 := by
  have h := norm_on_lattice A a e hact l
  rw [hzero, map_zero, Matrix.zero_mulVec] at h
  apply he
  rw [map_zero]
  ext i
  have hi := congrFun h i
  simp only [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (by norm_num)

/-- The original torus branch now consumes the character-lattice action
and regular parameter directly; nonzero norm is a deduction. -/
theorem exists_regular_fixed_for_toral_parameter
    {K : Type} [Field K]
    (p : Fin 4 → Fin 4) (s : Fin 4 → Bool) (reverse : Bool)
    (hp : Function.Bijective p)
    (hs : (∏ j, EvenDTrialityA2CocharactersR43.sign (s j)) = 1)
    (hcube : outerNumerator p s reverse * outerNumerator p s reverse *
      outerNumerator p s reverse = 8 • (1 : Mat))
    (a : L →+ L) (e : L →+ QVec) (he : Function.Injective e)
    (hact : ∀ l, (castMatrix (outerNumerator p s reverse)).mulVec (e l) = 2 • e (a l))
    (t : Multiplicative L →* Kˣ) (weights : Fin 4 → L)
    (hfixed : ∀ l, t (Multiplicative.ofAdd (a l)) = t (Multiplicative.ofAdd l))
    (hregular : ∀ i j : Fin 4, i < j →
      t (Multiplicative.ofAdd (weights i - weights j)) ≠ 1) :
    ∃ k : Fin 4,
      (outerNumerator p s reverse).mulVec
          (regularWitness (outerNumerator p s reverse) k) =
        2 • regularWitness (outerNumerator p s reverse) k ∧
      ∀ (i j : Fin 4), i < j → ∀ (u v : Bool),
        EvenDTrialityA2CocharactersR43.pairing
          (EvenDTrialityA2CocharactersR43.root i j u v)
          (regularWitness (outerNumerator p s reverse) k) ≠ 0 := by
  apply exists_regular_fixed p s reverse hp hs hcube
  intro hzero
  exact EvenDTrialityToralNormObstructionR44.regular_parameter_norm_not_zero
    a t weights hfixed hregular
    (zero_matrix_norm_on_lattice _ a e hact he hzero)

end Feit.EvenDTrialityToralLatticeBindingR44
