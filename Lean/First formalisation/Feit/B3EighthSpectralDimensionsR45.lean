import Feit.ProjectiveDiagonalCentralizerR6
import Feit.B3EightPrimeCentralizerR45

/-! The original dimension argument for q=3 mod8 in dimension7.
The same faithful matrix and its actual eigenbasis produce a primitive
8-eigenvalue. Rationality and the isometry reciprocal characteristic
polynomial give the two multiplicity symmetries. They force all four
primitive eigenspaces to have dimension1, leaving dimension3.
Actual primary-space descent/pairing and block maps are still separate;
this is not an EighthSpectrum existence assertion. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3EighthSpectralDimensionsR45
open Matrix ProjectiveDiagonalCentralizerR6

def residue (q : ℕ) : Fin 8 := ⟨q % 8, Nat.mod_lt _ (by decide)⟩

/-- Literal multiplicity in the given seven-vector eigenbasis. -/
def multiplicity (e : Fin 7 → Fin 8) (i : Fin 8) : ℕ :=
  Fintype.card {j : Fin 7 // e j = i}

theorem multiplicity_total (e : Fin 7 → Fin 8) :
    ∑ i : Fin 8, multiplicity e i = 7 := by
  unfold multiplicity
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (Equiv.sigmaFiberEquiv e)).trans (by decide)

theorem multiplicity_positive (e : Fin 7 → Fin 8) (j : Fin 7) :
    0 < multiplicity e (e j) := by
  letI : Nonempty {k : Fin 7 // e k = e j} := ⟨⟨j, rfl⟩⟩
  exact Fintype.card_pos

private theorem diagonal_fourth {K : Type*} [Field K]
    (zeta : Kˣ) (hzeta : zeta ^ 8 = 1) (e : Fin 7 → Fin 8)
    (he : ∀ j, (e j).val % 2 = 0) :
    (diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val)) ^ 4 = 1 := by
  have hpow (j : Fin 7) : (zeta ^ (e j).val) ^ 4 = 1 := by
    have hlt := (e j).isLt
    have hj := he j
    have hx : (e j).val = 0 ∨ (e j).val = 2 ∨
        (e j).val = 4 ∨ (e j).val = 6 := by omega
    rcases hx with hx | hx | hx | hx
    · simp only [hx, pow_zero, one_pow]
    · rw [hx, ← pow_mul, show 2 * 4 = 8 by decide, hzeta]
    · rw [hx, ← pow_mul, show 4 * 4 = 8 * 2 by decide, pow_mul, hzeta, one_pow]
    · rw [hx, ← pow_mul, show 6 * 4 = 8 * 3 by decide, pow_mul, hzeta, one_pow]
  apply Units.ext
  change (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K))) ^ 4 = 1
  rw [Matrix.diagonal_pow, Matrix.diagonal_eq_one]
  funext j
  exact congrArg (fun a : Kˣ => (a : K)) (hpow j)

/-- Order8 of the original element forces an odd exponent in this eigenbasis. -/
theorem primitive_exponent {K S : Type*} [Field K] [Group S]
    (rho : S →* GL (Fin 7) K) (hinj : Function.Injective rho)
    (s : S) (hs : orderOf s = 8) (zeta : Kˣ) (hzeta : zeta ^ 8 = 1)
    (e : Fin 7 → Fin 8) (k : GL (Fin 7) K)
    (hdiag : rho s = k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹) :
    ∃ j, (e j).val % 2 = 1 := by
  by_contra h
  push_neg at h
  have he (j) : (e j).val % 2 = 0 := by have := h j; omega
  have hd := diagonal_fourth zeta hzeta e he
  have hr : (rho s) ^ 4 = 1 := by
    rw [hdiag]
    change ((MulAut.conj k) (diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val))) ^ 4 = 1
    rw [← map_pow, hd, map_one]
  have hs4 : s ^ 4 = 1 := hinj (by simpa only [map_pow, map_one] using hr)
  have hh := orderOf_dvd_of_pow_eq_one hs4
  rw [hs] at hh
  norm_num at hh

/-- q=3 mod8 and reciprocal pairing join the four primitive exponents.
The seven-dimensional total then forbids a second primitive four-block. -/
theorem primitive_four_and_residual_three (q : ℕ) (hq : q % 8 = 3)
    (e : Fin 7 → Fin 8)
    (hF : ∀ i : Fin 8, multiplicity e (residue q * i) = multiplicity e i)
    (hinverse : ∀ i : Fin 8, multiplicity e (-i) = multiplicity e i)
    (hprimitive : ∃ j, (e j).val % 2 = 1) :
    multiplicity e 1 = 1 ∧ multiplicity e 3 = 1 ∧
    multiplicity e 5 = 1 ∧ multiplicity e 7 = 1 ∧
    multiplicity e 0 + multiplicity e 2 + multiplicity e 4 + multiplicity e 6 = 3 := by
  have hq8 : residue q = 3 := by apply Fin.ext; exact hq
  have h31 : multiplicity e 3 = multiplicity e 1 := by simpa [hq8] using hF 1
  have h71 : multiplicity e 7 = multiplicity e 1 := by simpa only [show -(1 : Fin 8) = 7 from by decide] using hinverse 1
  have h53 : multiplicity e 5 = multiplicity e 3 := by simpa only [show -(3 : Fin 8) = 5 from by decide] using hinverse 3
  obtain ⟨j, hj⟩ := hprimitive
  have hpos := multiplicity_positive e j
  have hlt := (e j).isLt
  have hindex : e j = 1 ∨ e j = 3 ∨ e j = 5 ∨ e j = 7 := by
    have hv : (e j).val = 1 ∨ (e j).val = 3 ∨ (e j).val = 5 ∨ (e j).val = 7 := by omega
    rcases hv with hv | hv | hv | hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Or.inl (Fin.ext hv))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hv)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext hv)))
  have hmpos : 0 < multiplicity e 1 := by
    rcases hindex with hh | hh | hh | hh
    · simpa only [hh] using hpos
    · simpa only [hh, h31] using hpos
    · simpa only [hh, h53, h31] using hpos
    · simpa only [hh, h71] using hpos
  have ht := multiplicity_total e
  simp [Fin.sum_univ_succ] at ht
  omega

/-- Same original matrix, with only the standard spectral symmetries as inputs. -/
theorem original_dimensions {K S : Type*} [Field K] [Group S]
    (rho : S →* GL (Fin 7) K) (hinj : Function.Injective rho)
    (s : S) (hs : orderOf s = 8) (zeta : Kˣ) (hzeta : zeta ^ 8 = 1)
    (e : Fin 7 → Fin 8) (k : GL (Fin 7) K)
    (hdiag : rho s = k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹)
    (q : ℕ) (hq : q % 8 = 3)
    (hF : ∀ i : Fin 8, multiplicity e (residue q * i) = multiplicity e i)
    (hinverse : ∀ i : Fin 8, multiplicity e (-i) = multiplicity e i) :
    multiplicity e 1 = 1 ∧ multiplicity e 3 = 1 ∧
    multiplicity e 5 = 1 ∧ multiplicity e 7 = 1 ∧
    multiplicity e 0 + multiplicity e 2 + multiplicity e 4 + multiplicity e 6 = 3 :=
  primitive_four_and_residual_three q hq e hF hinverse
    (primitive_exponent rho hinj s hs zeta hzeta e k hdiag)

end Feit.B3EighthSpectralDimensionsR45
