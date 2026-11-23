import Feit.CyclicJoiningTheorem

/-!
# Cyclic joining on the source's actual subgroup

Here the lower group is the given subgroup H, its normal subgroup is the
actual intersection N ∩ H, and the common quotient and both full preimages
are constructed from N H = A. The factor decomposition is expressed by
`IsComplement'`; no additional coprimality premise is needed for this proof.
-/

noncomputable section
namespace Feit.CyclicJoining
open CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]
    (hcover : N ⊔ H = ⊤) (χ : Irr N) (θ : Irr (N.subgroupOf H))

omit [IsCyclic (A ⧸ N)] in
/-- The full lower preimage is the literal intersection with H. -/
theorem lower_preimage_eq (E : Subgroup (A ⧸ N)) :
    quotientPreimage (N.subgroupOf H)
      (E.comap (commonQuotientEquiv N H hcover).toMonoidHom) =
      (quotientPreimage N E).subgroupOf H :=
  commonQuotient_preimage N H hcover E

/-- The full cyclic-joining conclusion for the actual groups A and H.
The only additional published background is the explicit coefficient
realization input on those two groups. -/
theorem cyclic_joining
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hinvχ : ∀ a : A, ∀ n : N, χ (conjugationAction N a n) = χ n)
    (hinvθ : ∀ h : H, ∀ m : N.subgroupOf H,
      θ (conjugationAction (N.subgroupOf H) h m) = θ m)
    (hfield : χ.field ≤ θ.field)
    (E₁ E₂ : Subgroup (A ⧸ N)) (hcomp : E₁.IsComplement' E₂)
    (X₁ : OnPreimage N χ E₁) (X₂ : OnPreimage N χ E₂)
    (Y₁ : OnPreimage (N.subgroupOf H) θ
      (E₁.comap (commonQuotientEquiv N H hcover).toMonoidHom))
    (Y₂ : OnPreimage (N.subgroupOf H) θ
      (E₂.comap (commonQuotientEquiv N H hcover).toMonoidHom))
    (h₁ : LocalCommonReturn N (N.subgroupOf H) χ θ
      (commonQuotientEquiv N H hcover) E₁ X₁ Y₁)
    (h₂ : LocalCommonReturn N (N.subgroupOf H) χ θ
      (commonQuotientEquiv N H hcover) E₂ X₂ Y₂) :
    ∃ (X : CharacterExtensions N χ) (Y : CharacterExtensions (N.subgroupOf H) θ),
      restrictionToPreimage N χ E₁ X = X₁ ∧ restrictionToPreimage N χ E₂ X = X₂ ∧
      restrictionToPreimage (N.subgroupOf H) θ
        (E₁.comap (commonQuotientEquiv N H hcover).toMonoidHom) Y = Y₁ ∧
      restrictionToPreimage (N.subgroupOf H) θ
        (E₂.comap (commonQuotientEquiv N H hcover).toMonoidHom) Y = Y₂ ∧
      ∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure θ.field σ → ∃ ℓ : A ⧸ N →* ℂˣ,
          (∀ a : A, (σ (X.val.closureValue a) : ℂ) =
            (ℓ (QuotientGroup.mk' N a) : ℂ) * X a) ∧
          (∀ h : H, (σ (Y.val.closureValue h) : ℂ) =
            (ℓ (QuotientGroup.mk' N (h : A)) : ℂ) * Y h) := by
  let : IsCyclic (H ⧸ N.subgroupOf H) :=
    isCyclic_of_injective (commonQuotientEquiv N H hcover).toMonoidHom
      (commonQuotientEquiv N H hcover).injective
  obtain ⟨X, Y, hX₁, hX₂, hY₁, hY₂, hreturn⟩ :=
    exists_common_return N (N.subgroupOf H) χ θ (commonQuotientEquiv N H hcover)
      hA hH hinvχ hinvθ hfield E₁ E₂ hcomp X₁ X₂ Y₁ Y₂ h₁ h₂
  refine ⟨X, Y, hX₁, hX₂, hY₁, hY₂, ?_⟩
  intro σ hσ
  obtain ⟨ℓ, hX, hY⟩ := hreturn σ hσ
  refine ⟨ℓ, ?_, ?_⟩
  · intro a
    calc
      (σ (X.val.closureValue a) : ℂ) =
          galois N χ hA σ (fun x hx => hσ x (hfield hx)) X a :=
        (CharacterExtensions.galois_apply N χ hA σ _ X a).symm
      _ = (ℓ • X) a := congrArg (fun T : CharacterExtensions N χ => T a) hX
      _ = _ := CharacterExtensions.smul_apply N χ ℓ X a
  · intro h
    calc
      (σ (Y.val.closureValue h) : ℂ) = galois (N.subgroupOf H) θ hH σ hσ Y h :=
        (CharacterExtensions.galois_apply (N.subgroupOf H) θ hH σ hσ Y h).symm
      _ = ((ℓ.comp (commonQuotientEquiv N H hcover).toMonoidHom) • Y) h :=
        congrArg (fun T : CharacterExtensions (N.subgroupOf H) θ => T h) hY
      _ = _ := CharacterExtensions.smul_apply (N.subgroupOf H) θ _ Y h

end Feit.CyclicJoining
