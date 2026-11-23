import Feit.FiniteSourceTwoColourTranslateR6
import Feit.SourceScalarGaloisLabelsR5

/-! The actual same-psi Galois power sends the constructed two-colour
label of lambda to the constructed label of lambda^u. Root membership is
preserved by the proved power permutation of the actual common-level torus.
The original scalar is retained; no determinant normalization is assumed. -/

noncomputable section
namespace Feit.FiniteSourceTwoColourPowerR6
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6 ScalarCosetStabilizerR3
open FiniteSourceTwoColourTranslateR6 FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3

variable {L : Type*} [Field L]

theorem stable_pow (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (lam : Lˣ)
    (hstable : Stable φ k lam) (u : ℕ) : Stable φ k (lam ^ u) := by
  apply (stable_iff φ k (lam ^ u)).mpr
  have h := (rootsOfUnity k L).pow_mem ((stable_iff φ k lam).mp hstable) u
  simpa only [map_pow, mul_pow, inv_pow] using h

theorem torus_power_mem_coset_iff (φ : MulAut Lˣ) (d u : ℕ)
    (hu : Function.Injective (fun x : fixedTorus φ d => x ^ u))
    (t x : fixedTorus φ d) (j : ℕ) :
    x.val ^ u ∈ coset j (t.val ^ u) ↔ x.val ∈ coset j t.val := by
  change (((t.val ^ u)⁻¹ * x.val ^ u) ^ j = 1) ↔ (t.val⁻¹ * x.val) ^ j = 1
  rw [← inv_pow, ← mul_pow, ← pow_mul, Nat.mul_comm u j, pow_mul]
  constructor
  · intro h
    have ht : (((t⁻¹ * x) ^ j) ^ u : fixedTorus φ d) = 1 := Subtype.ext h
    have he : (t⁻¹ * x) ^ j = 1 := hu (ht.trans (one_pow u).symm)
    exact congrArg Subtype.val he
  · intro h
    rw [h, one_pow]

theorem scalarColour_pow (φ : MulAut Lˣ) (d u : ℕ)
    (hu : Function.Injective (fun x : fixedTorus φ d => x ^ u))
    (t x : fixedTorus φ d) (k a b : ℕ) :
    scalarColour k (t.val ^ u) a b (x.val ^ u) = scalarColour k t.val a b x.val := by
  unfold scalarColour
  rw [torus_power_mem_coset_iff φ d u hu t x k,
    torus_power_mem_coset_iff φ d u hu t x (2 * k)]

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (hstable : Stable φ k lam) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

abbrev sourceExponent (σ : ℂ ≃ₐ[ℚ] ℂ) : ℕ :=
  SourceScalarGaloisLabelsR5.exponent F L p ψ φ Q hφ hQ
    (rank k a b).factorial (Nat.factorial_pos _) σ

theorem labels_power (σ : ℂ ≃ₐ[ℚ] ℂ) :
    SourceScalarGaloisLabelsR5.scalarLabelPower F L p ψ φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) σ
      (labels φ k lam hstable F p ψ h2kp a b ha hb) =
        labels φ k (lam ^ sourceExponent F p ψ φ Q hφ hQ k a b σ)
          (stable_pow φ k lam hstable _) F p ψ h2kp a b ha hb := by
  classical
  let u := sourceExponent F p ψ φ Q hφ hQ k a b σ
  let t := toTorus φ (2 * k) lam (largeStable φ k lam hstable) F p ψ h2kp
    (rank k a b) (two_k_le_rank k ha hb) ⟨lam, self_mem_support _ _⟩
  let ep := SourceScalarGaloisLabelsR5.scalarPowerPermutation F L p ψ φ Q hφ hQ
    (rank k a b).factorial (Nat.factorial_pos _) σ
  let eo := SourceScalarGaloisLabelsR5.boundedScalarPermutation F L p ψ φ Q hφ hQ
    (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) σ
  have hu : Function.Injective (fun x : fixedTorus φ (rank k a b).factorial => x ^ u) :=
    ep.injective
  apply Subtype.ext
  funext o
  obtain ⟨o, rfl⟩ := eo.surjective o
  rw [SourceScalarGaloisLabelsR5.scalarLabelPower_apply]
  obtain ⟨x, hx⟩ := Quotient.exists_rep o.val
  have hx' : Quotient.mk _ (ep x) = (eo o).val := by
    change SourceScalarGaloisLabelsR5.scalarOrbitPower F L p ψ φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) σ (Quotient.mk _ x) =
        SourceScalarGaloisLabelsR5.scalarOrbitPower F L p ψ φ Q hφ hQ
          (rank k a b).factorial (Nat.factorial_pos _) σ o.val
    exact congrArg _ hx
  rw [labels_apply φ k lam hstable F p ψ h2kp a b ha hb o x hx,
    labels_apply φ k (lam ^ u) (stable_pow φ k lam hstable u)
      F p ψ h2kp a b ha hb (eo o) (ep x) hx']
  exact (scalarColour_pow φ (rank k a b).factorial u hu t x k a b).symm

theorem labels_power_eq_scalar_iff (hab : a ≠ b) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (c : fixedTorus φ 1) :
    SourceScalarGaloisLabelsR5.scalarLabelPower F L p ψ φ Q hφ hQ
      (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) σ
      (labels φ k lam hstable F p ψ h2kp a b ha hb) =
        SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ
          (rank k a b).factorial (Nat.factorial_pos _) (rank k a b) c
          (labels φ k lam hstable F p ψ h2kp a b ha hb) ↔
      coset k (c.val * lam) = coset k (lam ^ sourceExponent F p ψ φ Q hφ hQ k a b σ) := by
  rw [labels_power]
  exact eq_comm.trans (labels_scalar_eq_iff F p ψ φ Q hφ hQ k h2kp lam
    (lam ^ sourceExponent F p ψ φ Q hφ hQ k a b σ) hstable
    (stable_pow φ k lam hstable _) a b ha hb hab c)

end Feit.FiniteSourceTwoColourPowerR6
