import Feit.ProjectiveTensor

/-!
# Domain twists of the projective multiplicity system

The conjugation identity of `red:normal-base` forces its scalar coboundary
identity. Consequently the same scalar corrects the inverse-factor
multiplicity representation. These conclusions follow from matrix identities;
no equivalence of ordinary characters or Clifford parametrisation is assumed.
-/

namespace Feit.ProjectiveDomainTwists

open Feit.ProjectiveCochains Feit.ProjectiveIntertwiners

variable {Q K : Type*} [Monoid Q] [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A literal scalar change of projective matrices determines the change of factor. -/
theorem coboundary_of_scalar_change
    (f g : Q → Q → Kˣ) (e : Q → Kˣ) (P : Q → (Matrix ι ι K)ˣ)
    (hf : HasMatrixFactor f (fun q => (P q : Matrix ι ι K)))
    (hg : HasMatrixFactor g (fun q => (e q : K) • (P q : Matrix ι ι K)))
    (q r : Q) : coboundary e q r = g q r / f q r := by
  have hm : ((e q : K) * (e r : K) * (f q r : K)) •
      (P (q * r) : Matrix ι ι K) =
      ((g q r : K) * (e (q * r) : K)) • (P (q * r) : Matrix ι ι K) := by
    simpa only [Matrix.smul_mul, Matrix.mul_smul, hf q r, smul_smul,
      mul_assoc, mul_left_comm, mul_comm] using hg q r
  have hs := scalar_eq_of_smul_unit_eq (P (q * r)) hm
  have hu : e q * e r * f q r = g q r * e (q * r) := by
    apply Units.ext
    simpa only [Units.val_mul] using hs
  apply (div_eq_iff_eq_mul).mpr
  change e q * e r = (g q r / f q r) * e (q * r)
  calc
    e q * e r = (e q * e r * f q r) / f q r := by simp
    _ = (g q r * e (q * r)) / f q r := by rw [hu]
    _ = _ := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Pulling back the projective matrices along an actual monoid map and
comparing them literally with a scalar twist forces the conjugation coboundary. -/
theorem coboundary_of_domain_return
    (τ : Q →* Q) (f : Q → Q → Kˣ) (e : Q → Kˣ)
    (P : Q → (Matrix ι ι K)ˣ)
    (hf : HasMatrixFactor f (fun q => (P q : Matrix ι ι K)))
    (hτ : ∀ q, (P (τ q) : Matrix ι ι K) = (e q : K) • (P q : Matrix ι ι K))
    (q r : Q) : coboundary e q r = f (τ q) (τ r) / f q r := by
  apply coboundary_of_scalar_change f (fun q r => f (τ q) (τ r)) e P hf
  intro v w
  simpa only [hτ] using Feit.ProjectiveTensor.matrixFactor_comap τ f
    (fun q => (P q : Matrix ι ι K)) hf v w

omit [Nonempty ι] in
/-- A scalar coboundary corrects an arbitrary inverse-factor matrix system. -/
theorem inverse_factor_of_coboundary
    (f g : Q → Q → Kˣ) (e : Q → Kˣ) (B : Q → Matrix ι ι K)
    (hB : HasMatrixFactor (fun q r => (g q r)⁻¹) B)
    (he : ∀ q r, coboundary e q r = g q r / f q r) :
    HasMatrixFactor (fun q r => (f q r)⁻¹) (cochainTwist e B) := by
  intro q r
  have hu : e q * e r * (g q r)⁻¹ = (f q r)⁻¹ * e (q * r) := by
    have hh := (div_eq_iff_eq_mul).mp (he q r)
    change e q * e r = (g q r / f q r) * e (q * r) at hh
    rw [hh]
    simp only [div_eq_mul_inv]
    calc
      _ = (f q r)⁻¹ * e (q * r) * (g q r * (g q r)⁻¹) := by ac_rfl
      _ = _ := by simp
  have hs := congrArg (fun x : Kˣ => (x : K)) hu
  simp only [Units.val_mul] at hs
  dsimp only [cochainTwist]
  rw [Matrix.smul_mul, Matrix.mul_smul, hB q r]
  simp only [smul_smul]
  rw [← mul_assoc, hs]

/-- The corrected conjugate multiplicity matrices have the original inverse
factor, derived from the associated system's literal domain-return identity. -/
theorem inverse_factor_domain_return
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (τ : Q →* Q) (f : Q → Q → Kˣ) (e : Q → Kˣ)
    (P : Q → (Matrix ι ι K)ˣ)
    (hf : HasMatrixFactor f (fun q => (P q : Matrix ι ι K)))
    (hτ : ∀ q, (P (τ q) : Matrix ι ι K) = (e q : K) • (P q : Matrix ι ι K))
    (B : Q → Matrix κ κ K) (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) B) :
    HasMatrixFactor (fun q r => (f q r)⁻¹)
      (cochainTwist e (fun q => B (τ q))) := by
  apply inverse_factor_of_coboundary f (fun q r => f (τ q) (τ r)) e (fun q => B (τ q))
  · exact Feit.ProjectiveTensor.matrixFactor_comap τ _ B hB
  · exact coboundary_of_domain_return τ f e P hf hτ

end Feit.ProjectiveDomainTwists
