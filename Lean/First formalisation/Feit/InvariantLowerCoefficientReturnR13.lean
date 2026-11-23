import Feit.InvariantLowerCoefficientOperatorsR13
import Feit.ProjectiveMatrixSemilinearR13

/-! One coefficient-field return for the SAME lower finite-cover model.
The normal trace condition is on its actual coefficient field; the quotient
cochain and semilinear map are constructed together and serve every operator. -/
noncomputable section
namespace Feit.InvariantLowerCoefficientReturnR13
open ProjectiveMatrixDuality InvariantLowerFiniteCoverR13
  InvariantLowerCyclotomicModelR13 InvariantLowerCoefficientOperatorsR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {H V : Type} [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (L : Subgroup H) [L.Normal]
  (τ : Representation ℂ L V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : L,
    τ.character (Feit.conjugationAction L h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover L τ hinv))

local notation "K" => cyclotomicClosure
local notation "W" => Fin (Module.finrank ℂ V) → K

theorem exists_operator_return (γ : K ≃+* K)
    (hfix : ∀ l : L, γ ((normal L τ hinv hB).character l) =
      (normal L τ hinv hB).character l) :
    ∃ v : H ⧸ L → Kˣ, ∃ T : W ≃ₛₗ[RingHomClass.toRingHom γ] W,
      v 1 = 1 ∧ (∀ l x, T (normal L τ hinv hB l x) =
        normal L τ hinv hB l (T x)) ∧
      ∀ h x, T ((operator L τ hinv hB h : Module.End K W) x) =
        (v (QuotientGroup.mk' L h) : K) •
          (operator L τ hinv hB h : Module.End K W) (T x) := by
  letI : Nonempty (Fin (Module.finrank ℂ V)) := ⟨⟨0, Module.finrank_pos⟩⟩
  letI := normal_absolutely_irreducible L τ hinv hB
  have hcov (h : H) (l : L) :
      MulAut.conj (projective L τ hinv hB h)
        (representationMatrixOver (normal L τ hinv hB) l) =
      representationMatrixOver (normal L τ hinv hB)
        (Feit.conjugationAction L h l) := by
    rw [MulAut.conj_apply, projective_covariance L τ hinv hB h l,
      mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨v, T, hv, hn, hret⟩ :=
    ProjectiveMatrixSemilinearR13.exists_projective_return L cyclotomicClosure.subtype
      (normal L τ hinv hB) (projective L τ hinv hB)
      (projective_one L τ hinv hB) (projective_normal L τ hinv hB)
      (projective_normal_mul L τ hinv hB) hcov γ hfix
  refine ⟨v, T, hv, hn, ?_⟩
  intro h x
  simpa only [matrix_action] using hret h x

end Feit.InvariantLowerCoefficientReturnR13
