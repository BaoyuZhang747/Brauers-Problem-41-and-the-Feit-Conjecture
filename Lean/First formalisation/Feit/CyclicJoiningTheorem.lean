import Feit.CyclicJoiningReturns
import Feit.CharacterExtensionQuotientComparison
import Feit.ComplementTransport

/-!
# Joining genuine cyclic extension characters

Both prescribed local extensions are realized simultaneously as restrictions
of global irreducible extensions. Their actual coefficient-difference lines
then agree on the two quotient factors, hence on the whole quotient. This
constructs the source conclusion without assuming a ratio-cocycle coboundary.
-/

noncomputable section
namespace Feit.CyclicJoining
open CharacterExtensions

variable {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (N : Subgroup A) [N.Normal] (M : Subgroup B) [M.Normal]
    (χ : Irr N) (θ : Irr M) (e : B ⧸ M ≃* A ⧸ N)

/-- The source's common coefficient return on the two actual full
preimages of a quotient factor. The common line is on that factor itself. -/
def LocalCommonReturn (E : Subgroup (A ⧸ N))
    (X : OnPreimage N χ E) (Y : OnPreimage M θ (E.comap e.toMonoidHom)) : Prop :=
  ∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
    FixesFieldInCyclotomicClosure θ.field σ → ∃ ℓ : E →* ℂˣ,
      (∀ a : quotientPreimage N E,
        (σ (X.val.closureValue a) : ℂ) = (ℓ (preimageMap N E a) : ℂ) * X a) ∧
      (∀ b : quotientPreimage M (E.comap e.toMonoidHom),
        (σ (Y.val.closureValue b) : ℂ) =
          (ℓ (ComplementTransport.factorEquiv e E
            (preimageMap M (E.comap e.toMonoidHom) b)) : ℂ) * Y b)

variable [IsCyclic (A ⧸ N)] [IsCyclic (B ⧸ M)]

/-- Local common returns identify the two actual global difference lines
on the specified quotient factor. -/
theorem difference_agrees_on_factor
    (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (hfield : χ.field ≤ θ.field) (E : Subgroup (A ⧸ N))
    (X : CharacterExtensions N χ) (Y : CharacterExtensions M θ)
    (X₀ : OnPreimage N χ E) (Y₀ : OnPreimage M θ (E.comap e.toMonoidHom))
    (hX : restrictionToPreimage N χ E X = X₀)
    (hY : restrictionToPreimage M θ (E.comap e.toMonoidHom) Y = Y₀)
    (hlocal : LocalCommonReturn N M χ θ e E X₀ Y₀)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ) :
    (difference N χ (galois N χ hA σ (fun x hx => hσ x (hfield hx)) X) X).comp E.subtype =
      ((difference M θ (galois M θ hB σ hσ Y) Y).comp e.symm.toMonoidHom).comp E.subtype := by
  obtain ⟨ℓ, hupper, hlower⟩ := hlocal σ hσ
  have h₁ := difference_on_preimage_of_return N χ E hA σ
    (fun x hx => hσ x (hfield hx)) X X₀ hX ℓ hupper
  have h₂ := difference_on_preimage_of_return M θ (E.comap e.toMonoidHom) hB σ hσ
    Y Y₀ hY (ℓ.comp (ComplementTransport.factorEquiv e E).toMonoidHom) hlower
  apply MonoidHom.ext
  intro q
  have hq₁ := DFunLike.congr_fun h₁ q
  have hq₂ := DFunLike.congr_fun h₂ ((ComplementTransport.factorEquiv e E).symm q)
  change _ = ℓ q at hq₁
  change (difference M θ (galois M θ hB σ hσ Y) Y) (e.symm (q : A ⧸ N)) =
    ℓ (ComplementTransport.factorEquiv e E ((ComplementTransport.factorEquiv e E).symm q)) at hq₂
  rw [MulEquiv.apply_symm_apply] at hq₂
  exact hq₁.trans hq₂.symm

/-- A common return for the actual global upper and lower extensions.
The local characters in the hypothesis are preserved by restriction. -/
theorem exists_common_return
    (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (hinvχ : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
    (hinvθ : ∀ b : B, ∀ m : M, θ (conjugationAction M b m) = θ m)
    (hfield : χ.field ≤ θ.field)
    (E₁ E₂ : Subgroup (A ⧸ N)) (hcomp : E₁.IsComplement' E₂)
    (X₁ : OnPreimage N χ E₁) (X₂ : OnPreimage N χ E₂)
    (Y₁ : OnPreimage M θ (E₁.comap e.toMonoidHom))
    (Y₂ : OnPreimage M θ (E₂.comap e.toMonoidHom))
    (h₁ : LocalCommonReturn N M χ θ e E₁ X₁ Y₁)
    (h₂ : LocalCommonReturn N M χ θ e E₂ X₂ Y₂) :
    ∃ (X : CharacterExtensions N χ) (Y : CharacterExtensions M θ),
      restrictionToPreimage N χ E₁ X = X₁ ∧ restrictionToPreimage N χ E₂ X = X₂ ∧
      restrictionToPreimage M θ (E₁.comap e.toMonoidHom) Y = Y₁ ∧
      restrictionToPreimage M θ (E₂.comap e.toMonoidHom) Y = Y₂ ∧
      ∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
        (hσ : FixesFieldInCyclotomicClosure θ.field σ),
        ∃ ℓ : A ⧸ N →* ℂˣ,
          galois N χ hA σ (fun x hx => hσ x (hfield hx)) X = ℓ • X ∧
          galois M θ hB σ hσ Y = (ℓ.comp e.toMonoidHom) • Y := by
  letI : CommGroup (A ⧸ N) := IsCyclic.commGroup
  obtain ⟨X, hX₁, hX₂⟩ := simultaneous_restriction_surjective N χ E₁ E₂ hcomp hinvχ X₁ X₂
  obtain ⟨Y, hY₁, hY₂⟩ := simultaneous_restriction_surjective M θ
    (E₁.comap e.toMonoidHom) (E₂.comap e.toMonoidHom)
    (ComplementTransport.comap_isComplement e E₁ E₂ hcomp) hinvθ Y₁ Y₂
  refine ⟨X, Y, hX₁, hX₂, hY₁, hY₂, ?_⟩
  intro σ hσ
  let d := difference N χ (galois N χ hA σ (fun x hx => hσ x (hfield hx)) X) X
  let t := difference M θ (galois M θ hB σ hσ Y) Y
  have he : d = t.comp e.symm.toMonoidHom := by
    apply CyclicCharacterJoining.hom_ext E₁ E₂ hcomp
    · exact difference_agrees_on_factor N M χ θ e hA hB hfield E₁ X Y X₁ Y₁ hX₁ hY₁ h₁ σ hσ
    · exact difference_agrees_on_factor N M χ θ e hA hB hfield E₂ X Y X₂ Y₂ hX₂ hY₂ h₂ σ hσ
  have ht : d.comp e.toMonoidHom = t := by
    rw [he]
    apply MonoidHom.ext
    intro q
    exact congrArg t (e.symm_apply_apply q)
  refine ⟨d, (difference_smul N χ _ X).symm, ?_⟩
  rw [ht]
  exact (difference_smul M θ _ Y).symm

end Feit.CyclicJoining
