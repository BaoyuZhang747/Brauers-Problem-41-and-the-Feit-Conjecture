import Feit.B3EighthSpectralDimensionsR45

/-! Reciprocal multiplicities from the SAME nondegenerate preserved form.
The Gram matrix in the actual eigenbasis is invertible. Its nonzero
permutation entries and the literal isometry equation force reciprocal
eigenvalues, hence a bijection of the exponent fibers. No reciprocal
multiplicity, pairing permutation or dimension conclusion is supplied. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3EighthReciprocalSpectrumR45
open Matrix B3EighthSpectralDimensionsR45 ProjectiveDiagonalCentralizerR6

variable {K : Type*} [Field K]

theorem reciprocal_matching (zeta : Kˣ) (hzeta : orderOf zeta = 8)
    (e : Fin 7 → Fin 8) (gram : GL (Fin 7) K)
    (hform : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)))ᵀ *
      (gram : Matrix (Fin 7) (Fin 7) K) *
      Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)) = gram) :
    ∃ v : Equiv.Perm (Fin 7), ∀ j, e (v j) = -e j := by
  obtain ⟨v, hv⟩ := ProjectiveDiagonalCentralizerR6.exists_nonzero_permutation K (Fin 7) gram
  refine ⟨v, ?_⟩
  intro j
  have hh := congrArg (fun a : Matrix (Fin 7) (Fin 7) K => a (v j) j) hform
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  have heq : ((zeta ^ (e (v j)).val : Kˣ) : K) *
      ((zeta ^ (e j).val : Kˣ) : K) = 1 := by
    apply (mul_right_cancel₀ (hv j))
    calc
      _ = ((zeta ^ (e (v j)).val : Kˣ) : K) * (gram : Matrix (Fin 7) (Fin 7) K) (v j) j *
          ((zeta ^ (e j).val : Kˣ) : K) := by ring
      _ = (gram : Matrix (Fin 7) (Fin 7) K) (v j) j := hh
      _ = 1 * (gram : Matrix (Fin 7) (Fin 7) K) (v j) j := by rw [one_mul]
  have hu : zeta ^ ((e (v j)).val + (e j).val) = 1 := by
    apply Units.ext
    simpa only [pow_add, Units.val_mul, Units.val_one] using heq
  have hd := orderOf_dvd_of_pow_eq_one hu
  rw [hzeta] at hd
  have ha : e (v j) + e j = 0 := by
    apply Fin.ext
    exact Nat.mod_eq_zero_of_dvd hd
  exact eq_neg_of_add_eq_zero_left ha

theorem reciprocal_multiplicity (zeta : Kˣ) (hzeta : orderOf zeta = 8)
    (e : Fin 7 → Fin 8) (gram : GL (Fin 7) K)
    (hform : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)))ᵀ *
      (gram : Matrix (Fin 7) (Fin 7) K) *
      Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)) = gram) (i : Fin 8) :
    B3EighthSpectralDimensionsR45.multiplicity e (-i) =
      B3EighthSpectralDimensionsR45.multiplicity e i := by
  obtain ⟨v, hv⟩ := reciprocal_matching zeta hzeta e gram hform
  apply Fintype.card_congr
  exact v.subtypeEquiv (fun j => by
    constructor
    · intro hj
      rw [hv j, hj, neg_neg]
    · intro hj
      have hn := congrArg (fun a : Fin 8 => -a) hj
      simpa only [hv j, neg_neg] using hn)

theorem original_dimensions {S : Type*} [Group S]
    (rho : S →* GL (Fin 7) K) (hinj : Function.Injective rho)
    (s : S) (hs : orderOf s = 8) (zeta : Kˣ) (hzeta : orderOf zeta = 8)
    (e : Fin 7 → Fin 8) (k gram : GL (Fin 7) K)
    (hdiag : rho s = k * diagonalUnit K (Fin 7) (fun j => zeta ^ (e j).val) * k⁻¹)
    (hform : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)))ᵀ *
      (gram : Matrix (Fin 7) (Fin 7) K) *
      Matrix.diagonal (fun j => ((zeta ^ (e j).val : Kˣ) : K)) = gram)
    (q : ℕ) (hq : q % 8 = 3)
    (hF : ∀ i : Fin 8, B3EighthSpectralDimensionsR45.multiplicity e ((B3EighthSpectralDimensionsR45.residue q) * i) =
      B3EighthSpectralDimensionsR45.multiplicity e i) :
    B3EighthSpectralDimensionsR45.multiplicity e 1 = 1 ∧
    B3EighthSpectralDimensionsR45.multiplicity e 3 = 1 ∧
    B3EighthSpectralDimensionsR45.multiplicity e 5 = 1 ∧
    B3EighthSpectralDimensionsR45.multiplicity e 7 = 1 ∧
    B3EighthSpectralDimensionsR45.multiplicity e 0 +
      B3EighthSpectralDimensionsR45.multiplicity e 2 +
      B3EighthSpectralDimensionsR45.multiplicity e 4 +
      B3EighthSpectralDimensionsR45.multiplicity e 6 = 3 := by
  have hz : zeta ^ 8 = 1 := hzeta ▸ pow_orderOf_eq_one zeta
  exact B3EighthSpectralDimensionsR45.original_dimensions rho hinj s hs zeta hz e k hdiag q hq
    hF (reciprocal_multiplicity zeta hzeta e gram hform)

end Feit.B3EighthReciprocalSpectrumR45
