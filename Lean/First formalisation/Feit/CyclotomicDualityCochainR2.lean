import Feit.CoefficientDualityCochainR2
import Feit.ExtensionGaloisActions

/-!
# The literal Qab duality cochain and relative coefficient returns

The associated matrices and normal representation are over the actual
cyclotomic closure. The field fixer acts there directly. Intertwiners,
return cochains and all exact identities are constructed, with the same
duality cochain chosen before the field fixer is quantified.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Feit.ProjectiveMatrixDuality

open ProjectiveCochains

variable {G ι : Type*} [Group G] [Finite G]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (N : Subgroup G) [N.Normal]
  (θ : Irr N) (F : IntermediateField ℚ ℂ) (hF : θ.field ≤ F)
  (ρ : Representation cyclotomicClosure N (ι → cyclotomicClosure))
  [Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype ρ)]
  (hρ : ∀ n, (ρ.character n : ℂ) = θ n)
  (P : G → (Matrix ι ι cyclotomicClosure)ˣ)

include hF hρ in
theorem exists_cyclotomic_duality_cochain
    (hPone : P 1 = 1)
    (hPleft : ∀ (n : N) g, P (n.val * g) = representationMatrixOver ρ n * P g)
    (hPcov : ∀ g n, MulAut.conj (P g) (representationMatrixOver ρ n) =
      representationMatrixOver ρ (conjugationAction N g n))
    (α : (G ⧸ N) → (G ⧸ N) → cyclotomicClosureˣ)
    (hα : ∀ q r, IsOfFinOrder (α q r))
    (hfactor : HasMatrixFactor
      (fun g h => α (QuotientGroup.mk' N g) (QuotientGroup.mk' N h))
      (fun g => (P g : Matrix ι ι cyclotomicClosure)))
    (d : MulAut G) (hd : N.map d.toMonoidHom = N)
    (hquot : ∀ g, QuotientGroup.mk' N (d g) = QuotientGroup.mk' N g)
    (hθ : ∀ n, θ (normalAutomorphism N d hd n) = star (θ n)) :
    ∃ c : G ⧸ N → cyclotomicClosureˣ,
    ∃ T : (Matrix ι ι cyclotomicClosure)ˣ,
      c 1 = 1 ∧
      (∀ g, P (d g) = scalar (c (QuotientGroup.mk' N g)) * MulAut.conj T (dual (P g))) ∧
      (∀ q r, coboundary c q r = α q r ^ 2) ∧
      (∀ q, IsOfFinOrder (c q)) ∧
      (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure F σ →
        ∃ r : G ⧸ N → cyclotomicClosureˣ,
        ∃ S : (Matrix ι ι cyclotomicClosure)ˣ, r 1 = 1 ∧
          (∀ g, coefficient σ.toRingEquiv (P g) =
            scalar (r (QuotientGroup.mk' N g)) * MulAut.conj S (P g)) ∧
          ∀ q, unitAction σ.toRingEquiv (c q) / c q = r q ^ 2) ∧
      (∀ (g : G) (e : cyclotomicClosureˣ), d g = g → P g = scalar e →
        c (QuotientGroup.mk' N g) = e ^ 2) := by
  have hchar : ∀ n, (coordinateScalarExtension cyclotomicClosure.subtype ρ).character
      (normalAutomorphism N d hd n) =
      star ((coordinateScalarExtension cyclotomicClosure.subtype ρ).character n) := by
    intro n
    simp only [coordinateScalarExtension_character]
    change (ρ.character (normalAutomorphism N d hd n) : ℂ) = star (ρ.character n : ℂ)
    rw [hρ, hρ]
    exact hθ n
  obtain ⟨c, T, hc, hT, hδ, hfinite, hreturns, hcentral⟩ :=
    exists_duality_cochain_all_returns (K := cyclotomicClosure) (G := G) (ι := ι)
      N cyclotomicClosure.subtype ρ P hPone hPleft hPcov
      α hα hfactor d hd hquot hchar
  refine ⟨c, T, hc, hT, hδ, hfinite, ?_, hcentral⟩
  intro σ hσ
  apply hreturns σ.toRingEquiv
  intro n
  apply hσ (ρ.character n)
  apply hF
  rw [hρ]
  exact mem_characterField (θ : N → ℂ) n

end Feit.ProjectiveMatrixDuality
