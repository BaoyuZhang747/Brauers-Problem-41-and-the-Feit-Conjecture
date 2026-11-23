import Feit.TrialityTorusOriginalPreimageR44

/-! Original toral Step5 joining. The odd-primary lower extension is made
on the actual, possibly nonsplit pair stabilizer and transported to the
canonical quotient preimage. Its upper partner's exact original field
makes the local common return the trivial line. The retained joining
engine then preserves all four prescribed restrictions. The complementary
factor pair is the earlier T2 result, not a new split assumption on U3. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityTorusOriginalJoiningR44
open CharacterExtensions TrialityTorusOriginalLowerR44 TrialityTorusOriginalPreimageR44

variable {A : Type} [Group A] [Finite A] (S B : Subgroup A) [S.Normal]
  (T : Subgroup B) [T.Normal] (theta : Irr T)
  (hintersection : pairStabilizer T theta ⊓ (originalProjection S B).ker = T)
local notation "H" => originalLower B T theta
local notation "th" => originalTheta S B T theta hintersection

/-- The literal pair stabilizer supplies invariance of the same transported
lower character, with no new invariant-character input. -/
theorem original_lower_invariant (h : H) (n : S.subgroupOf H) :
    th (conjugationAction (S.subgroupOf H) h n) = th n := by
  obtain ⟨b, hb, he⟩ := h.property
  change (b : A) = (h : A) at he
  let e := normalEquiv S B T theta hintersection
  let t := e.symm n
  have hcoords : e (conjugationAction T b t) =
      conjugationAction (S.subgroupOf H) h n := by
    apply Subtype.ext
    apply Subtype.ext
    change ((b : A) * ((t : B) : A) * (b : A)⁻¹) =
      (h : A) * ((n : H) : A) * (h : A)⁻¹
    rw [he, normalEquiv_symm_val]
  simp only [originalTheta, VirtualFiberProduct.pullbackIrr_apply]
  change theta (e.symm (conjugationAction (S.subgroupOf H) h n)) = theta (e.symm n)
  rw [← hcoords, e.symm_apply_apply]
  exact (Irr.automorphism_eq_self_iff _ theta).mp hb t

variable (hcover : S ⊔ originalLower B T theta = ⊤)
  (chi : Irr S) (E3 : Subgroup (A ⧸ S))

/-- Both actual odd-primary extensions have field inside the same K, so
their common quotient line is literally 1. -/
theorem original_odd_common_return
    (hfield : chi.field ≤ theta.field)
    (X3 : OnPreimage S chi E3) (hX3 : X3.val.field = chi.field)
    (Y3 : OnPreimage (S.subgroupOf H) th
      (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom))
    (hY3 : Y3.val.field = theta.field) :
    CyclicJoining.LocalCommonReturn S (S.subgroupOf H) chi th
      (commonQuotientEquiv S H hcover) E3 X3 Y3 := by
  intro tau hfix
  have hf : FixesFieldInCyclotomicClosure theta.field tau := by
    simpa only [originalTheta_field] using hfix
  refine ⟨1, ?_, ?_⟩
  · intro a
    have he := (X3.val.fixes_field_iff_fixes_closureValue tau).mp
      (fun z hz => hf z (hfield (hX3.le hz))) a
    rw [he, Irr.closureValue_coe]
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  · intro b
    have he := (Y3.val.fixes_field_iff_fixes_closureValue tau).mp
      (fun z hz => hf z (hY3.le hz)) b
    rw [he, Irr.closureValue_coe]
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]

variable [IsCyclic (A ⧸ S)]

/-- Combine the independently derived original upper odd extension with
the constructed SAME-theta nonsplit lower extension and the retained T2
pair. The four restrictions, including the newly constructed lower Y3,
are retained exactly. -/
theorem original_toral_join_from_upper
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hinv : ∀ a : A, ∀ n : S, chi (conjugationAction S a n) = chi n)
    (hfield : chi.field ≤ theta.field)
    (j : B) (hinverter : ∀ t : T, conjugationAction T j t = t⁻¹)
    (hpi : originalProjection S B j = 1)
    [IsCyclic (primaryLower T theta (originalProjection S B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection S B) E3))]
    (hodd : Odd (Nat.card (primaryLower T theta (originalProjection S B) E3 ⧸
      T.subgroupOf (primaryLower T theta (originalProjection S B) E3))))
    (hBrauer3 : BrauerRealisationInput (primaryLower T theta (originalProjection S B) E3))
    (X3 : OnPreimage S chi E3) (hX3 : X3.val.field = chi.field)
    (Em : Subgroup (A ⧸ S)) (hcomp : Em.IsComplement' E3)
    (Xm : OnPreimage S chi Em)
    (Ym : OnPreimage (S.subgroupOf H) th
      (Em.comap (commonQuotientEquiv S H hcover).toMonoidHom))
    (hm : CyclicJoining.LocalCommonReturn S (S.subgroupOf H) chi th
      (commonQuotientEquiv S H hcover) Em Xm Ym) :
    ∃ Y3 : OnPreimage (S.subgroupOf H) th
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom),
      Y3.val.field = theta.field ∧
    ∃ (X : CharacterExtensions S chi) (Y : CharacterExtensions (S.subgroupOf H) th),
      restrictionToPreimage S chi Em X = Xm ∧
      restrictionToPreimage S chi E3 X = X3 ∧
      restrictionToPreimage (S.subgroupOf H) th
        (Em.comap (commonQuotientEquiv S H hcover).toMonoidHom) Y = Ym ∧
      restrictionToPreimage (S.subgroupOf H) th
        (E3.comap (commonQuotientEquiv S H hcover).toMonoidHom) Y = Y3 ∧
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure theta.field tau → ∃ ell : A ⧸ S →* ℂˣ,
          (∀ a : A, (tau (X.val.closureValue a) : ℂ) =
            (ell (QuotientGroup.mk' S a) : ℂ) * X a) ∧
          (∀ h : H, (tau (Y.val.closureValue h) : ℂ) =
            (ell (QuotientGroup.mk' S (h : A)) : ℂ) * Y h) := by
  obtain ⟨_, _, Y3, hY3, _⟩ := original_canonical_lower_odd_extension
    S B T theta hintersection E3 hcover j hinverter hpi hodd hBrauer3
  have hf : chi.field ≤ (th).field := by simpa only [originalTheta_field] using hfield
  have h3 := original_odd_common_return S B T theta hintersection hcover chi E3 hfield X3 hX3 Y3 hY3
  obtain ⟨X, Y, hXm, hX3r, hYm, hY3r, hreturn⟩ := CyclicJoining.cyclic_joining
    S H hcover chi th hA hH hinv
    (original_lower_invariant S B T theta hintersection) hf Em E3 hcomp Xm X3 Ym Y3 hm h3
  refine ⟨Y3, hY3, X, Y, hXm, hX3r, hYm, hY3r, ?_⟩
  intro tau hfix
  exact hreturn tau (by simpa only [originalTheta_field] using hfix)

end Feit.TrialityTorusOriginalJoiningR44
