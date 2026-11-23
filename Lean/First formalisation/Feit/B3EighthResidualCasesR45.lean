import Feit.B3EighthOriginalDimensionsR45

/-! The actual residual rank3 spectrum in the original q=3mod8 case.
The determinant of the SAME original isometry, together with the checked
four primitive dimensions, leaves precisely identity, two minus signs,
or one reciprocal fourth-root pair. No residual spectral alternative
is assumed. Identifying the latter two centralizers with the original
O2/torus factors is the remaining precise structural application. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3EighthResidualCasesR45
open Matrix B3EighthSpectralDimensionsR45 ProjectiveDiagonalCentralizerR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerFixedDeterminantR7

private theorem exponent_total (e : Fin 7 → Fin 8) :
    ∑ i : Fin 8, B3EighthSpectralDimensionsR45.multiplicity e i * i.val =
      ∑ j : Fin 7, (e j).val := by
  simpa [B3EighthSpectralDimensionsR45.multiplicity] using
    Fintype.sum_fiberwise' e (fun i : Fin 8 => i.val)

theorem determinant_exponent {K : Type*} [Field K]
    (zeta : Kˣ) (hzeta : orderOf zeta = 8) (e : Fin 7 → Fin 8)
    (hdet : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K))).det = 1) :
    (∑ i : Fin 8, B3EighthSpectralDimensionsR45.multiplicity e i * i.val) % 8 = 0 := by
  have hp : (∏ j : Fin 7, zeta ^ (e j).val) = 1 := by
    apply Units.ext
    simpa only [Units.coe_prod, Units.val_one, Matrix.det_diagonal] using hdet
  rw [Finset.prod_pow_eq_pow_sum] at hp
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [hzeta] at hd
  rw [exponent_total]
  exact Nat.mod_eq_zero_of_dvd hd

/-- These are the three actual eigenvalue multisets of the residual block. -/
def ResidualCases (e : Fin 7 → Fin 8) : Prop :=
  (B3EighthSpectralDimensionsR45.multiplicity e 0 = 3 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 2 = 0 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 4 = 0 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 6 = 0) ∨
  (B3EighthSpectralDimensionsR45.multiplicity e 0 = 1 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 2 = 0 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 4 = 2 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 6 = 0) ∨
  (B3EighthSpectralDimensionsR45.multiplicity e 0 = 1 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 2 = 1 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 4 = 0 ∧
   B3EighthSpectralDimensionsR45.multiplicity e 6 = 1)

theorem residual_cases {K : Type*} [Field K]
    (zeta : Kˣ) (hzeta : orderOf zeta = 8) (e : Fin 7 → Fin 8)
    (hdet : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K))).det = 1)
    (h1 : B3EighthSpectralDimensionsR45.multiplicity e 1 = 1)
    (h3 : B3EighthSpectralDimensionsR45.multiplicity e 3 = 1)
    (h5 : B3EighthSpectralDimensionsR45.multiplicity e 5 = 1)
    (h7 : B3EighthSpectralDimensionsR45.multiplicity e 7 = 1)
    (h26 : B3EighthSpectralDimensionsR45.multiplicity e 6 =
      B3EighthSpectralDimensionsR45.multiplicity e 2) : ResidualCases e := by
  have ht := multiplicity_total e
  have hd := determinant_exponent zeta hzeta e hdet
  simp [Fin.sum_univ_succ, h1, h3, h5, h7, h26] at ht hd
  unfold ResidualCases
  omega

/-- Literal determinant-one is preserved when passing to the same eigenbasis. -/
theorem diagonal_determinant {K S : Type*} [Field K] [Group S]
    (rho : S →* GL (Fin 7) K) (s : S) (zeta : Kˣ)
    (e : Fin 7 → Fin 8) (k : GL (Fin 7) K)
    (hdiag : rho s = k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹)
    (hdet : GeneralLinearGroup.det (rho s) = 1) :
    (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K))).det = 1 := by
  have hh := congrArg GeneralLinearGroup.det hdiag
  rw [hdet, map_mul, map_mul, map_inv] at hh
  rw [mul_comm (GeneralLinearGroup.det k)
    (GeneralLinearGroup.det (diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val))),
    mul_assoc, mul_inv_cancel, mul_one] at hh
  have hval := congrArg (fun x : Kˣ => (x : K)) hh.symm
  simpa only [GeneralLinearGroup.val_det_apply, diagonalUnit, Units.val_one] using hval

/-- No spectral-dimension, reciprocal or Frobenius multiplicity input remains. -/
theorem original_residual_cases {K S : Type*} [Field K] [Group S]
    (rho : S →* GL (Fin 7) K) (hinj : Function.Injective rho)
    (s : S) (hs : orderOf s = 8) (zeta : Kˣ) (hzeta : orderOf zeta = 8)
    (e : Fin 7 → Fin 8) (k gram : GL (Fin 7) K)
    (hdiag : rho s = k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹)
    (hform : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)))ᵀ *
      (gram : Matrix (Fin 7) (Fin 7) K) *
      Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)) = gram)
    (sigma : K ≃+* K) (q : ℕ) (hq : q % 8 = 3)
    (hzetaF : scalarAction K false sigma zeta = zeta ^ q)
    (hfixed : ambient (Fin 7) K (Equiv.refl _) false sigma (rho s) = rho s)
    (hdet : GeneralLinearGroup.det (rho s) = 1) : ResidualCases e := by
  obtain ⟨h1,h3,h5,h7,_⟩ := B3EighthOriginalDimensionsR45.original_dimensions rho hinj
    s hs zeta hzeta e k gram hdiag hform sigma q hq hzetaF hfixed
  have hfixed' : ambient (Fin 7) K (Equiv.refl _) false sigma
      (k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹) =
      k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹ := by
    simpa only [← hdiag] using hfixed
  have h26 := B3EighthOriginalDimensionsR45.original_frobenius_multiplicity
    sigma q zeta hzeta hzetaF e k hfixed' 2
  have hq8 : residue q = 3 := by apply Fin.ext; exact hq
  have h26' : B3EighthSpectralDimensionsR45.multiplicity e 6 =
      B3EighthSpectralDimensionsR45.multiplicity e 2 := by
    simpa only [hq8, show (3 : Fin 8) * 2 = 6 from by decide] using h26
  exact residual_cases zeta hzeta e (diagonal_determinant rho s zeta e k hdiag hdet)
    h1 h3 h5 h7 h26'

end Feit.B3EighthResidualCasesR45
