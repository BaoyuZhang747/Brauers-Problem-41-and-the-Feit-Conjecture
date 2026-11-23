import Feit.CharacterExtensionJoining

/-! A literal local coefficient return identifies the restriction of the
actual global quotient twist. The argument uses freeness of the extension
torsor, so it never divides by a possibly zero character value. -/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    [IsCyclic (A ⧸ N)] (θ : Irr N)

theorem difference_on_preimage_of_return
    (E : Subgroup (A ⧸ N)) (hA : BrauerRealisationInput A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ)
    (X : CharacterExtensions N θ) (Y : OnPreimage N θ E)
    (hres : restrictionToPreimage N θ E X = Y) (ℓ : E →* ℂˣ)
    (hreturn : ∀ b : quotientPreimage N E,
      (σ (Y.val.closureValue b) : ℂ) = (ℓ (preimageMap N E b) : ℂ) * Y b) :
    (difference N θ (galois N θ hA σ hσ X) X).comp E.subtype = ℓ := by
  let : Nonempty (OnPreimage N θ E) := ⟨Y⟩
  let d := difference N θ (galois N θ hA σ hσ X) X
  let e := preimageQuotientEquiv N E
  have hg : restrictionToPreimage N θ E (galois N θ hA σ hσ X) =
      (ℓ.comp e.toMonoidHom) • Y := by
    apply ext
    intro b
    have hc : X.val.closureValue (b : A) = Y.val.closureValue b := by
      apply Subtype.ext
      simp only [Irr.closureValue_coe]
      simpa only [restrictionToPreimage_apply] using
        congrArg (fun Z : OnPreimage N θ E => Z b) hres
    rw [restrictionToPreimage_apply, galois_apply, hc, hreturn, smul_apply]
    rfl
  have hd : d.comp (quotientInclusion N (quotientPreimage N E)) = ℓ.comp e.toMonoidHom := by
    apply smul_right_cancel Y
    have ht := congrArg (restrictionToPreimage N θ E)
      (difference_smul N θ (galois N θ hA σ hσ X) X)
    change restriction N θ _ _ (d • X) = _ at ht
    rw [restriction_smul] at ht
    change d.comp (quotientInclusion N (quotientPreimage N E)) •
      restrictionToPreimage N θ E X = _ at ht
    rw [hres, hg] at ht
    exact ht
  apply MonoidHom.ext
  intro q
  obtain ⟨r, rfl⟩ := e.surjective q
  have hr := DFunLike.congr_fun hd r
  change d (quotientInclusion N (quotientPreimage N E) r) = ℓ (e r) at hr
  change d (e r : A ⧸ N) = ℓ (e r)
  rw [preimageQuotientEquiv_coe]
  exact hr

end Feit.CharacterExtensions
