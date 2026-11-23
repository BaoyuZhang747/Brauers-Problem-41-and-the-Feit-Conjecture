import Feit.B3EighthReciprocalSpectrumR45
import Feit.RationalSemisimpleSpectralDataR8

/-! Both spectral symmetries now come from the SAME original matrix.
Entrywise q-Frobenius fixedness uses the retained exact eigenvalue-matching
proof. The literal nondegenerate invariant Gram matrix gives reciprocity.
Only ordinary diagonalization and original matrix/Frobenius/form data are
inputs; no multiplicity or primitive-four-space dimension is assumed.
Descent of the paired primary spaces and explicit block maps remain open. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3EighthOriginalDimensionsR45
open Matrix ProjectiveDiagonalCentralizerR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerFixedDeterminantR7

variable {K : Type*} [Field K]

private theorem exponent_injective (zeta : Kˣ) (hzeta : orderOf zeta = 8) :
    Function.Injective (fun i : Fin 8 => zeta ^ i.val) := by
  intro i j h
  apply Fin.ext
  exact pow_injOn_Iio_orderOf (by simpa only [Set.mem_Iio, hzeta] using i.isLt)
    (by simpa only [Set.mem_Iio, hzeta] using j.isLt) h

theorem eigenvalue_multiplicity (zeta : Kˣ) (hzeta : orderOf zeta = 8)
    (e : Fin 7 → Fin 8) (i : Fin 8) :
    ProjectiveDiagonalCentralizerR6.multiplicity K (Fin 7) (fun j => zeta ^ (e j).val)
      (zeta ^ i.val) = B3EighthSpectralDimensionsR45.multiplicity e i := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun j => (exponent_injective zeta hzeta).eq_iff)

private theorem eigenvalue_frobenius (zeta : Kˣ) (hzeta : orderOf zeta = 8)
    (q : ℕ) (i : Fin 8) :
    zeta ^ (((B3EighthSpectralDimensionsR45.residue q) * i).val) = (zeta ^ i.val) ^ q := by
  calc
    zeta ^ (((B3EighthSpectralDimensionsR45.residue q) * i).val) = zeta ^ ((i.val * q) % 8) := by
      congr 1
      simp [B3EighthSpectralDimensionsR45.residue, Fin.val_mul, Nat.mul_mod, Nat.mul_comm]
    _ = zeta ^ (i.val * q) := by simpa only [hzeta] using pow_mod_orderOf zeta (i.val * q)
    _ = (zeta ^ i.val) ^ q := pow_mul zeta i.val q

theorem original_frobenius_multiplicity
    (sigma : K ≃+* K) (q : ℕ) (zeta : Kˣ) (hzeta : orderOf zeta = 8)
    (hzetaF : scalarAction K false sigma zeta = zeta ^ q)
    (e : Fin 7 → Fin 8) (k : GL (Fin 7) K)
    (hfixed : ambient (Fin 7) K (Equiv.refl _) false sigma
      (k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹) =
      k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹) (i : Fin 8) :
    B3EighthSpectralDimensionsR45.multiplicity e ((B3EighthSpectralDimensionsR45.residue q) * i) =
      B3EighthSpectralDimensionsR45.multiplicity e i := by
  have hh := RationalSemisimpleSpectralDataR8.fixed_conjugate_multiplicity K (Fin 7)
    (Equiv.refl _) false sigma k (fun j => zeta ^ (e j).val) hfixed (zeta ^ i.val)
  have hp : scalarAction K false sigma (zeta ^ i.val) = zeta ^ (((B3EighthSpectralDimensionsR45.residue q) * i).val) := by
    rw [map_pow, hzetaF, ← pow_mul]
    rw [eigenvalue_frobenius zeta hzeta, ← pow_mul, Nat.mul_comm]
  rw [hp, eigenvalue_multiplicity zeta hzeta e,
    eigenvalue_multiplicity zeta hzeta e] at hh
  exact hh

/-- The dimension-four primitive part and dimension-three residual part
of the original seven-dimensional isometry, with symmetries derived. -/
theorem original_dimensions {S : Type*} [Group S]
    (rho : S →* GL (Fin 7) K) (hinj : Function.Injective rho)
    (s : S) (hs : orderOf s = 8) (zeta : Kˣ) (hzeta : orderOf zeta = 8)
    (e : Fin 7 → Fin 8) (k gram : GL (Fin 7) K)
    (hdiag : rho s = k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹)
    (hform : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)))ᵀ *
      (gram : Matrix (Fin 7) (Fin 7) K) *
      Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)) = gram)
    (sigma : K ≃+* K) (q : ℕ) (hq : q % 8 = 3)
    (hzetaF : scalarAction K false sigma zeta = zeta ^ q)
    (hfixed : ambient (Fin 7) K (Equiv.refl _) false sigma (rho s) = rho s) :
    B3EighthSpectralDimensionsR45.multiplicity e 1 = 1 ∧
    B3EighthSpectralDimensionsR45.multiplicity e 3 = 1 ∧
    B3EighthSpectralDimensionsR45.multiplicity e 5 = 1 ∧
    B3EighthSpectralDimensionsR45.multiplicity e 7 = 1 ∧
    B3EighthSpectralDimensionsR45.multiplicity e 0 +
      B3EighthSpectralDimensionsR45.multiplicity e 2 +
      B3EighthSpectralDimensionsR45.multiplicity e 4 +
      B3EighthSpectralDimensionsR45.multiplicity e 6 = 3 := by
  have hfixed' : ambient (Fin 7) K (Equiv.refl _) false sigma
      (k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹) =
      k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹ := by
    simpa only [← hdiag] using hfixed
  exact B3EighthReciprocalSpectrumR45.original_dimensions rho hinj s hs zeta hzeta e k gram
    hdiag hform q hq (original_frobenius_multiplicity sigma q zeta hzeta hzetaF e k hfixed')

end Feit.B3EighthOriginalDimensionsR45
