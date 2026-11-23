import Feit.CyclicNormCocycle
import Feit.CyclicNormGaloisRestriction
import Feit.CyclicNormExtensionReturns
import Feit.CyclotomicKummerCocycle

/-! All coefficient returns of the actual chosen extension are determined
by its return at a lift of the relative field generator. Both cocycle laws
and kernel triviality are proved from actual character and field data. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicNormMatchingReturns

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (θ : Irr N) (X : CharacterExtensions N θ)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (hA : BrauerRealisationInput A)
    {g : A ⧸ N} (hg : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers g)
    (t : cyclotomicClosureˣ)
    (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

omit [Finite A] [Normal ℚ E] in
theorem kummer_line_eq_one_of_fixed
    (σ : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (htE : (t : ℂ) ∈ E) (hfix : FixesFieldInCyclotomicClosure E σ.val) :
    CyclotomicKummerCocycle.line hg K (hKE.trans hE) t ht σ = 1 := by
  apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
  rw [CyclotomicKummerCocycle.line_generator]
  have hr : CyclotomicKummerCocycle.ratio t σ.val = 1 := by
    apply Units.ext
    rw [CyclotomicKummerCocycle.ratio_val, hfix _ htE, div_self t.ne_zero]
    rfl
  change CyclotomicKummerCocycle.complexRatio t σ.val = 1
  simp only [CyclotomicKummerCocycle.complexRatio, hr, map_one]

/-- The generator matching and the two value-field containments suffice
for every actual coefficient automorphism fixing K. -/
theorem returnLine_eq_kummer
    (hX : X.val.field ≤ E) (htE : (t : ℂ) ∈ E)
    (τ : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE τ) = ⊤)
    (hτ : CyclicNormExtensionReturns.returnLine N θ X K (hKE.trans hE) hθ hA τ g =
      CyclotomicKummerCocycle.complexRatio t τ.val) :
    CyclicNormExtensionReturns.returnLine N θ X K (hKE.trans hE) hθ hA =
      CyclotomicKummerCocycle.line hg K (hKE.trans hE) t ht := by
  apply CyclicNormCocycle.eq_of_generator_and_kernel
    (ExtensionGaloisCocycleAction.lineAction N K (hKE.trans hE)) _ _
    (by
      intro σ δ
      exact CyclicNormExtensionReturns.returnLine_mul N θ X K (hKE.trans hE) hθ hA σ δ)
    (by
      intro σ δ
      exact CyclotomicKummerCocycle.line_mul hg K (hKE.trans hE) t ht σ δ)
    (CyclicNormGaloisRestriction.restriction K E hKE hE) τ hgen
  · exact CyclotomicKummerCocycle.line_unique hg K (hKE.trans hE) t ht τ _ hτ
  · intro σ hσ
    have hfix := (CyclicNormGaloisRestriction.restriction_eq_one_iff K E hKE hE σ).mp hσ
    rw [CyclicNormExtensionReturns.returnLine_eq_one_of_fixed N θ X K
      (hKE.trans hE) hθ hA σ (fun x hx => hfix x (hX hx)),
      kummer_line_eq_one_of_fixed N K E hKE hE hg t ht σ htE hfix]

end Feit.CyclicNormMatchingReturns
