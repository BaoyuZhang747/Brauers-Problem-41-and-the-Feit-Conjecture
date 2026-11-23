import Feit.TypeA4ComponentSquareR13
import Feit.TypeA4PositiveSquareR13
import Feit.TypeA4QuadraticDeterminantR13
import Feit.PositiveRationalPrimePowerR13
import Mathlib.Algebra.Algebra.Pi

/-! Actual split components of the A4 longest-word square at a prime
parameter have scalar value p^m with 0 <= m <= 20. The scalar, its
positivity and its determinant equation are all derived from the original
quotient and the same split equivalence. -/
noncomputable section
namespace Feit.TypeA4PrimeComponentR13
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 TypeA4LongestWordR13

theorem exists_component_exponent (hBasis : TypeABasisInput.{0})
    (p : ℕ) (hp : p.Prime) {J : Type*} (n : J → ℕ)
    (hn : ∀ j, NeZero (n j))
    (e : TypeA ℚ 5 (p : ℚ) ≃ₐ[ℚ] Π j, Matrix (Fin (n j)) (Fin (n j)) ℚ)
    (j : J) :
    ∃ m : ℕ, m ≤ 20 ∧ e (delta (p : ℚ) ^ 2) j = (p : ℚ) ^ m • 1 := by
  classical
  letI : NeZero (n j) := hn j
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  let rho : TypeA ℚ 5 (p : ℚ) →ₐ[ℚ] Matrix (Fin (n j)) (Fin (n j)) ℚ :=
    (Pi.evalAlgHom ℚ (fun k => Matrix (Fin (n k)) (Fin (n k)) ℚ) j).comp e.toAlgHom
  have hrho : Function.Surjective rho := by
    intro M
    refine ⟨e.symm (Pi.single j M), ?_⟩
    change e (e.symm (Pi.single j M)) j = M
    rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  obtain ⟨c, hc⟩ := TypeA4ComponentSquareR13.exists_square_scalar (p : ℚ) rho hrho
  change Matrix.scalar (Fin (n j)) c = (e (delta (p : ℚ)) j) ^ 2 at hc
  have hcsq : e (delta (p : ℚ) ^ 2) j = c • 1 := by
    rw [map_pow]
    change (e (delta (p : ℚ)) j) ^ 2 = c • 1
    simpa only [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal] using hc.symm
  have hcpos : 0 < c := TypeA4PositiveSquareR13.component_scalar_pos
    hBasis (p : ℚ) hpQ n hn e j c (by simpa only [pow_two] using hcsq)
  obtain ⟨a, ha, hdet⟩ :=
    TypeA4QuadraticDeterminantR13.exists_det_delta_sq_exponent (p : ℚ) hpQ.ne' rho
  have hdc : Matrix.det (rho (delta (p : ℚ) ^ 2)) = c ^ (n j) := by
    change Matrix.det (e (delta (p : ℚ) ^ 2) j) = _
    rw [hcsq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have ha' : a ≤ n j := by simpa only [Fintype.card_fin] using ha
  have hd : 0 < n j := Nat.pos_of_ne_zero (NeZero.ne (n j))
  obtain ⟨m, hm, hcm⟩ := PositiveRationalPrimePowerR13.exists_bounded_exponent
    c p (n j) a 20 hcpos hp hd ha' (hdc.symm.trans hdet)
  exact ⟨m, hm, hcsq.trans (congrArg (fun x : ℚ => x •
    (1 : Matrix (Fin (n j)) (Fin (n j)) ℚ)) hcm)⟩

end Feit.TypeA4PrimeComponentR13
