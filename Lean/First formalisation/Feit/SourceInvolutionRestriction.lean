import Feit.SourceAbelianTwoDetectorGroups
import Feit.SameExtensionTowerFields

/-! Literal external semidirect coordinates for the involution assertion in
`abelian_two_detector.tex` lines 154--161. The representation below is the
restriction of one prescribed X, pulled across the explicit subgroup
isomorphism; its original N-values and its field are preserved exactly. -/

noncomputable section
namespace Feit.AbelianTwoSemidirectGeometry

open SemidirectProduct
open NumberField
open scoped IsMulCommutative

variable {N O P : Type*} [Group N] [Group O] [Group P]
  (φ : O × P →* MulAut N)

def involutionAction (t : O × P) : Subgroup.zpowers t →* MulAut N :=
  φ.comp (Subgroup.zpowers t).subtype

abbrev InvolutionAmbient (t : O × P) := N ⋊[involutionAction φ t] Subgroup.zpowers t

def involutionEquiv (t : O × P) : InvolutionAmbient φ t ≃* involutionGroup φ t where
  toFun x := ⟨⟨x.left, (x.right : O × P)⟩, x.right.property⟩
  invFun x := ⟨(x : Ambient φ).left, ⟨(x : Ambient φ).right, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem involutionEquiv_inl (t : O × P) (n : N) :
    ((involutionEquiv φ t (SemidirectProduct.inl n) : involutionGroup φ t) : Ambient φ) =
      SemidirectProduct.inl n := rfl

@[simp] theorem involutionEquiv_inr (t : O × P) (q : Subgroup.zpowers t) :
    ((involutionEquiv φ t (SemidirectProduct.inr q) : involutionGroup φ t) : Ambient φ) =
      SemidirectProduct.inr (q : O × P) := rfl

def bottomCharacter (ρ : Irr N) : Irr (normalN φ) :=
  Irr.ofOrdinary (ρ.realization.pullbackOfEquiv (normalEquiv φ).symm)

@[simp] theorem bottomCharacter_apply (ρ : Irr N) (x : normalN φ) :
    bottomCharacter φ ρ x = ρ ((normalEquiv φ).symm x) := by
  change ρ.realization.character ((normalEquiv φ).symm x) = _
  rw [ρ.realization_character]

@[simp] theorem bottomCharacter_field (ρ : Irr N) : (bottomCharacter φ ρ).field = ρ.field :=
  (ρ.realization.pullback_field (normalEquiv φ).symm.toMonoidHom
    (normalEquiv φ).symm.surjective).trans ρ.realization_field

variable [Finite N] [Finite O] [Finite P]
  (ρ : Irr N) (X : CharacterExtensions (normalN φ) (bottomCharacter φ ρ))

instance (t : O × P) : Finite (InvolutionAmbient φ t) :=
  Finite.of_equiv (involutionGroup φ t) (involutionEquiv φ t).symm.toEquiv

/-- The actual prescribed X restricted to the external N semidirect <t>. -/
def literalInvolutionRestriction (t : O × P) : OrdinaryIrreducibleCharacter (InvolutionAmbient φ t) :=
  (CharacterExtensions.ordinaryRestriction (normalN φ) (bottomCharacter φ ρ)
    (involutionGroup φ t) (normalN_le_involutionGroup φ t) X).pullbackOfEquiv
      (involutionEquiv φ t)

@[simp] theorem literalInvolutionRestriction_apply (t : O × P) (x : InvolutionAmbient φ t) :
    (literalInvolutionRestriction φ ρ X t).character x =
      X.val (((involutionEquiv φ t x) : involutionGroup φ t) : Ambient φ) := by
  change X.val.realization.character _ = _
  rw [X.val.realization_character]
  rfl

/-- The normal restriction is the original rho, without replacing X. -/
@[simp] theorem literalInvolutionRestriction_inl (t : O × P) (n : N) :
    (literalInvolutionRestriction φ ρ X t).character (SemidirectProduct.inl n) = ρ n := by
  rw [literalInvolutionRestriction_apply, involutionEquiv_inl]
  exact (X.property (normalEquiv φ n)).trans (by simp)

@[simp] theorem literalInvolutionRestriction_field (t : O × P) :
    (literalInvolutionRestriction φ ρ X t).field =
      (CharacterExtensions.restriction (normalN φ) (bottomCharacter φ ρ)
        (involutionGroup φ t) (normalN_le_involutionGroup φ t) X).val.field :=
  OrdinaryIrreducibleCharacter.pullback_field _ _ (involutionEquiv φ t).surjective

theorem literalInvolutionRestriction_field_le (t : O × P) :
    (literalInvolutionRestriction φ ρ X t).field ≤ X.val.field := by
  rw [literalInvolutionRestriction_field]
  exact CharacterExtensions.restriction_field_le (normalN φ) (bottomCharacter φ ρ)
    X (involutionGroup φ t) (normalN_le_involutionGroup φ t)

theorem literalInvolutionRestriction_degree_dvd_two
    (hrational : ρ.field = ⊥) (t : O × P) (ht : orderOf t = 2)
    (hB : BrauerRealisationInput (involutionGroup φ t)) :
    Module.finrank ℚ (literalInvolutionRestriction φ ρ X t).field ∣ 2 := by
  rw [literalInvolutionRestriction_field]
  have hQ : IsPGroup 2
      (involutionGroup φ t ⧸ (normalN φ).subgroupOf (involutionGroup φ t)) :=
    IsPGroup.of_card (n := 1) (by simpa using involutionQuotient_card φ t ht)
  have hd := AbelianTwoExtensionDegree.finrank_dvd_of_rational
    ((normalN φ).subgroupOf (involutionGroup φ t))
    (CharacterExtensions.normalCharacter (normalN φ) (bottomCharacter φ ρ)
      (involutionGroup φ t) (normalN_le_involutionGroup φ t))
    (CharacterExtensions.restriction (normalN φ) (bottomCharacter φ ρ)
      (involutionGroup φ t) (normalN_le_involutionGroup φ t) X)
    (by simp [hrational]) hB hQ
  rwa [involutionQuotient_card φ t ht] at hd

theorem literalInvolutionRestriction_quadratic_degree
    (hrational : ρ.field = ⊥) (t : O × P) (ht : orderOf t = 2)
    (hB : BrauerRealisationInput (involutionGroup φ t)) :
    Module.finrank ℚ (literalInvolutionRestriction φ ρ X t).field ≤ 2 :=
  Nat.le_of_dvd (by decide)
    (literalInvolutionRestriction_degree_dvd_two φ ρ X hrational t ht hB)

theorem literalInvolutionRestriction_galois_exponent
    (hrational : ρ.field = ⊥) (t : O × P) (ht : orderOf t = 2)
    (hB : BrauerRealisationInput (involutionGroup φ t)) :
    Monoid.exponent ((literalInvolutionRestriction φ ρ X t).field ≃ₐ[ℚ]
      (literalInvolutionRestriction φ ρ X t).field) ∣ 2 := by
  let C := (literalInvolutionRestriction φ ρ X t).field
  obtain ⟨m, hm, hC⟩ := (literalInvolutionRestriction φ ρ X t).hasCyclotomicConductor
  let : NeZero m := ⟨hm.ne'⟩
  let : FiniteDimensional ℚ C := RelativePrimarySeparation.finite_of_le hC
  let : IsAbelianGalois ℚ C := AbelianFieldModularity.subfield_isAbelianGalois hm C hC
  have hd := literalInvolutionRestriction_degree_dvd_two φ ρ X hrational t ht hB
  exact Group.exponent_dvd_nat_card.trans ((IsGalois.card_aut_eq_finrank ℚ C) ▸ hd)

theorem literalInvolutionRestriction_field_bound
    (hrational : ρ.field = ⊥) (t : O × P) (ht : orderOf t = 2)
    (hB : BrauerRealisationInput (involutionGroup φ t)) {r : ℕ} (hr : 0 < r)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ r →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1) :
    (literalInvolutionRestriction φ ρ X t).field ≤ cyclotomicField (8 * r) := by
  rw [literalInvolutionRestriction_field]
  exact CharacterExtensions.restriction_quadratic_field (normalN φ) (bottomCharacter φ ρ)
    X (involutionGroup φ t) (normalN_le_involutionGroup φ t)
    (by simp [hrational]) hB (by rw [involutionQuotient_card φ t ht]) hr he

end Feit.AbelianTwoSemidirectGeometry
