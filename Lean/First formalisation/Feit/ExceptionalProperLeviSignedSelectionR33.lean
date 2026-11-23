import Feit.SignedGaloisOperatorFieldR7
import Feit.FiniteBimoduleContractionR8
import Feit.CoprimeMultiplicitySourceGeometryR2

/-! The native selection step in the original proper-Levi proof. The unique
signed DL preimage is chosen once. Its lower invariance, complex value-field
containment and signed cohomological contraction are deductions from the same
operator and actual normal-product comparison. These raw source clauses still
require the original exceptional group/Levi/series/geometry interpretation. -/
noncomputable section
namespace Feit.ExceptionalProperLeviSignedSelectionR33

/-- One original signed preimage supplies all three internal attachment
obligations for the cyclic proper-Levi matched-pair construction. -/
theorem exists_selected_lower
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    (R : (N.subgroupOf H → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf H))) (chi : Irr N) (s d : ℕ)
    (hSigned : ∃! theta : Irr (N.subgroupOf H), theta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hseries : ∀ (h : H) (theta : Irr (N.subgroupOf H)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta ∈ series)
    (hCovariance : ∀ (h : H) (theta : Irr (N.subgroupOf H)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta).closureValue n =
        R theta.closureValue (conjugationAction N h.val n))
    (hGalois : ∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
    (normalTrace : N × N.subgroupOf H → ℂ)
    (hComparison : ∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      FiniteBimoduleContractionR8.contract normalTrace (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ)) :
    ∃ theta : Irr (N.subgroupOf H), theta ∈ series ∧
      (∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      chi.field ≤ theta.field ∧
      (∀ h : H, ∀ m : N.subgroupOf H,
        theta (conjugationAction (N.subgroupOf H) h m) = theta m) ∧
      FiniteBimoduleContractionR8.contract normalTrace (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^(s + d) * chi n := by
  obtain ⟨theta, htheta, hunique⟩ := hSigned
  refine ⟨theta, htheta.1, htheta.2, ?_, ?_, ?_⟩
  · exact SignedGaloisOperatorFieldR7.field_le R chi theta s htheta.2
      (hGalois theta htheta.1)
  · intro h m
    have hfix : Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta =
        theta := by
      apply hunique _ ⟨hseries h theta htheta.1, ?_⟩
      intro n
      calc
        chi n = chi (conjugationAction N h.val n) := (hinv h.val n).symm
        _ = ((-1 : cyclotomicClosure)^s *
            R theta.closureValue (conjugationAction N h.val n) : ℂ) := htheta.2 _
        _ = ((-1 : cyclotomicClosure)^s *
            R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) h)
              theta).closureValue n : ℂ) := by rw [hCovariance h theta htheta.1]
    simpa only [Irr.domainConjugate_apply] using
      congrArg (fun eta : Irr (N.subgroupOf H) => eta m) hfix
  · rw [hComparison theta htheta.1]
    funext n
    have hsign : (-1 : cyclotomicClosure)^s * (-1 : cyclotomicClosure)^s = 1 := by
      rw [← mul_pow]
      simp
    have he : R theta.closureValue n = (-1 : cyclotomicClosure)^s * chi.closureValue n := by
      rw [SignedGaloisOperatorFieldR7.closure_equality R chi theta s htheta.2,
        ← mul_assoc, hsign, one_mul]
    have heC : (R theta.closureValue n : ℂ) = (-1 : ℂ)^s * chi n := by
      simpa using congrArg (fun z : cyclotomicClosure => (z : ℂ)) he
    rw [heC, pow_add]
    ring

end Feit.ExceptionalProperLeviSignedSelectionR33
