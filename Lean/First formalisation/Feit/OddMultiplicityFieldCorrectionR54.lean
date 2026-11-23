import Feit.OddMultiplicityFieldDeterminantR54
import Feit.CyclotomicDualityCochainR2
import Feit.SignedOddCochainCorrectionR2

/-!
# A single odd signed correction from actual projective and virtual data

Both cochains are constructed: c from normal duality and h from the actual
integral virtual multiplicity determinant. Their common correction is chosen
before all coefficient automorphisms and all source quotient-kernel scalars.
No cochain existence or cochain identity is a premise of this theorem.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddMultiplicityFieldCorrectionR54
open ProjectiveMatrixDuality ProjectiveCochains CentralCocycleExtension

variable {A Z B : Type*} [Group A] [CommGroup Z] [Group B]
  [Finite A] [Finite Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* cyclotomicClosureˣ)
  {r : ℕ} [Nonempty (Fin r)]
  (θ : Irr N) (F : IntermediateField ℚ ℂ) (hF : θ.field ≤ F)
  (ρ : Representation cyclotomicClosure N (Fin r → cyclotomicClosure))
  [Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype ρ)]
  (hρ : ∀ n, (ρ.character n : ℂ) = θ n)
  (P : A → (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
  (hP1 : P 1 = 1)
  (hPmul : ∀ a b, P a * P b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))
  (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrixOver ρ n * P g)
  (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrixOver ρ n) =
    representationMatrixOver ρ (conjugationAction N g n))
  (d : MulAut A) (hd : N.map d.toMonoidHom = N)
  (hquot : ∀ g, QuotientGroup.mk' N (d g) = QuotientGroup.mk' N g)
  (hθ : ∀ n, θ (normalAutomorphism N d hd n) = star (θ n))
  (π : A →* B) (hπ : Function.Surjective π) (β : VirtualCharacter B)
  (hβ : ∀ a : A, VirtualCharacter.character β (π a) ∈ F)
  (m : ℤ) (hm : Odd m)
  (hpair : characterInnerProduct
    (coordinateScalarExtension cyclotomicClosure.subtype ρ).character
    (fun n : N => VirtualCharacter.character β (π n.val)) = m)
  (hG : BrauerRealisationInput (Extension N α))
  (hQ : BrauerRealisationInput (Extension N α ⧸ normal N α))

include hF hρ hP1 hPmul hPleft hPcov hd hquot hθ hπ hβ hm hpair hG hQ in
theorem exists_single_correction :
    ∃ k : A ⧸ N → cyclotomicClosureˣ,
      k 1 = 1 ∧
      (∀ q t, coboundary k q t = (ι (α q t))⁻¹) ∧
      (∀ q, IsOfFinOrder (k q)) ∧
      (∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
        (_hσ : FixesFieldInCyclotomicClosure F σ)
        (v : A ⧸ N → cyclotomicClosureˣ)
        (S : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ), v 1 = 1 →
        (∀ g, coefficient σ.toRingEquiv (P g) =
          scalar (v (QuotientGroup.mk' N g)) * MulAut.conj S (P g)) →
        ∀ q, unitAction σ.toRingEquiv (k q) / k q = (v q)⁻¹) ∧
      (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure F σ →
        ∃ v : A ⧸ N → cyclotomicClosureˣ,
        ∃ S : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ,
          v 1 = 1 ∧
          (∀ g, coefficient σ.toRingEquiv (P g) =
            scalar (v (QuotientGroup.mk' N g)) * MulAut.conj S (P g)) ∧
          ∀ q, unitAction σ.toRingEquiv (k q) / k q = (v q)⁻¹) ∧
      (∀ (g : A) (e : cyclotomicClosureˣ), π g = 1 → d g = g → P g = scalar e →
        k (QuotientGroup.mk' N g) = e⁻¹) := by
  have hPN (n : N) : P n.val = representationMatrixOver ρ n := by
    simpa only [mul_one, hP1] using hPleft n 1
  have hfactor : HasMatrixFactor
      (fun a b => ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)))
      (fun a => (P a : Matrix (Fin r) (Fin r) cyclotomicClosure)) := by
    intro a b
    simpa only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul]
      using congrArg Units.val (hPmul a b)
  obtain ⟨c, T, hc1, hT, hcf, hct, hcr, hcs⟩ :=
    exists_cyclotomic_duality_cochain N θ F hF ρ hρ P hP1 hPleft hPcov
      (fun q t => ι (α q t)) (fun q t => ι.isOfFinOrder (isOfFinOrder_of_finite _))
      hfactor d hd hquot hθ
  obtain ⟨h, hh1, hhf, hht, hhr, hhs⟩ :=
    OddMultiplicityFieldDeterminantR54.exists_virtual_determinant_cochain
      N α ι ρ P hP1 hPmul hPN π hπ β F hβ m hpair hG hQ
  have hkret (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hσ : FixesFieldInCyclotomicClosure F σ)
      (v : A ⧸ N → cyclotomicClosureˣ)
      (S : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ) (hv1 : v 1 = 1)
      (hv : ∀ g, coefficient σ.toRingEquiv (P g) =
        scalar (v (QuotientGroup.mk' N g)) * MulAut.conj S (P g)) :
      ∀ q, unitAction σ.toRingEquiv (SignedOddCochainCorrectionR2.correction h c m q) /
        SignedOddCochainCorrectionR2.correction h c m q = (v q)⁻¹ := by
    have hU (a : A) : S⁻¹ * coefficient σ.toRingEquiv (P a) =
        scalar (v (QuotientGroup.mk' N a)) * P a * S⁻¹ := by
      rw [hv, MulAut.conj_apply]
      rw [← mul_assoc, ← (scalar_commute (v (QuotientGroup.mk' N a)) S⁻¹).eq, mul_assoc]
      simp only [mul_assoc, inv_mul_cancel_left]
    exact SignedOddCochainCorrectionR2.coefficient_return h c m hm σ.toRingEquiv v
      (hhr σ hσ v S⁻¹ hU)
      (cochain_coefficient_return_over N cyclotomicClosure.subtype ρ P hPN d hquot
        c v hc1 hv1 σ.toRingEquiv T S hT hv)
  refine ⟨SignedOddCochainCorrectionR2.correction h c m,
    SignedOddCochainCorrectionR2.correction_one h c m hh1 hc1,
    SignedOddCochainCorrectionR2.factor h c m hm _ hhf hcf,
    (fun q => SignedOddCochainCorrectionR2.isOfFinOrder h c m q (hht q) (hct q)),
    hkret, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨v, S, hv1, hv, _⟩ := hcr σ hσ
    exact ⟨v, S, hv1, hv, hkret σ hσ v S hv1 hv⟩
  · intro g e hg hdg he
    exact SignedOddCochainCorrectionR2.scalar h c m hm _ e
      (hhs g e hg he) (hcs g e hdg he)

end Feit.OddMultiplicityFieldCorrectionR54
