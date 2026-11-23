import Feit.RationalExtensionTowerR11
import Feit.S3SemidirectParityR11

/-! The literal rational extension over a subgroup of S3. All parity and
local-subgroup geometry is derived; only the given order-two extensions
and the registered realization input for the actual middle group remain. -/
noncomputable section
namespace Feit.RationalS3ExtensionR11
open SemidirectProduct S3SemidirectParityR11 CharacterExtensions

variable {N : Type*} [Group N] [Finite N]
  (Gamma : Subgroup (Equiv.Perm (Fin 3))) (phi : Gamma →* MulAut N)
  (rho : Irr N)

def bottomCharacter : Irr (normalN Gamma phi) :=
  Irr.ofOrdinary (rho.realization.pullbackOfEquiv (normalEquiv Gamma phi).symm)

@[simp] theorem bottomCharacter_apply (x : normalN Gamma phi) :
    bottomCharacter Gamma phi rho x = rho ((normalEquiv Gamma phi).symm x) := by
  exact congrFun rho.realization_character ((normalEquiv Gamma phi).symm x)

@[simp] theorem bottomCharacter_field : (bottomCharacter Gamma phi rho).field = rho.field :=
  (rho.realization.pullback_field (normalEquiv Gamma phi).symm.toMonoidHom
    (normalEquiv Gamma phi).symm.surjective).trans rho.realization_field

private theorem normalEquiv_conjugation (a : Ambient Gamma phi) (n : N) :
    (normalEquiv Gamma phi).symm
      (conjugationAction (normalN Gamma phi) a (normalEquiv Gamma phi n)) =
      a.left * phi a.right n * a.left⁻¹ := by
  change (a * SemidirectProduct.inl n * a⁻¹).left = _
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]

theorem bottomCharacter_invariant
    (hinv : ∀ gamma : Gamma, ∀ n : N, rho (phi gamma n) = rho n)
    (a : Ambient Gamma phi) (x : normalN Gamma phi) :
    bottomCharacter Gamma phi rho (conjugationAction (normalN Gamma phi) a x) =
      bottomCharacter Gamma phi rho x := by
  obtain ⟨n, rfl⟩ := (normalEquiv Gamma phi).surjective x
  rw [bottomCharacter_apply, normalEquiv_conjugation, Irr.apply_conj,
    hinv, bottomCharacter_apply, MulEquiv.symm_apply_apply]

/-- The supplied local extension is transported onto the exact normal character
used by the restriction of the eventual global extension. -/
theorem local_extension (H : Subgroup Gamma)
    (chi : Irr (N ⋊[restrictedAction Gamma phi H] H)) (hchi : chi.field = ⊥)
    (hrestriction : ∀ n : N, chi (SemidirectProduct.inl n) = rho n) :
    ∃ Y : CharacterExtensions ((normalN Gamma phi).subgroupOf (preimage Gamma phi H))
      (normalCharacter (normalN Gamma phi) (bottomCharacter Gamma phi rho)
        (preimage Gamma phi H) (normalN_le_preimage Gamma phi H)),
      Y.val.field = ⊥ := by
  let e := preimageEquiv Gamma phi H
  let chiC := Irr.ofOrdinary (chi.realization.pullbackOfEquiv e.symm)
  have hvalue (c : preimage Gamma phi H) : chiC c = chi (e.symm c) :=
    congrFun chi.realization_character (e.symm c)
  have hf : chiC.field = chi.field :=
    (chi.realization.pullback_field e.symm.toMonoidHom e.symm.surjective).trans
      chi.realization_field
  refine ⟨⟨chiC, ?_⟩, hf.trans hchi⟩
  intro n
  have he : e.symm (n : preimage Gamma phi H) =
      SemidirectProduct.inl n.val.val.left := by
    apply SemidirectProduct.ext
    · rfl
    · apply Subtype.ext
      exact n.property
  rw [hvalue, he, hrestriction, normalCharacter_apply, bottomCharacter_apply,
    normalEquiv_symm_apply]
  rfl

/-- The manuscript lemma red:rational-s3-extension, on the original N and
actual Gamma action. No faithful action or field-of-definition premise. -/
theorem exists_rational_extension
    (hB : BrauerRealisationInput (middle Gamma phi)) (hrat : rho.field = ⊥)
    (hinv : ∀ gamma : Gamma, ∀ n : N, rho (phi gamma n) = rho n)
    (hloc : ∀ H : Subgroup Gamma, Nat.card H = 2 →
      ∃ chi : Irr (N ⋊[restrictedAction Gamma phi H] H),
        chi.field = ⊥ ∧ ∀ n : N, chi (SemidirectProduct.inl n) = rho n) :
    ∃ chi : Irr (N ⋊[phi] Gamma), chi.field = ⊥ ∧
      ∀ n : N, chi (SemidirectProduct.inl n) = rho n := by
  letI := middleQuotient_cyclic Gamma phi
  letI := upperQuotient_cyclic Gamma phi
  have hrat0 : (bottomCharacter Gamma phi rho).field = ⊥ :=
    (bottomCharacter_field Gamma phi rho).trans hrat
  obtain ⟨X, hX⟩ := RationalExtensionTowerR11.exists_rational_extension_of_local
    (normalN Gamma phi) (bottomCharacter Gamma phi rho) (middle Gamma phi)
    (normalN_le_middle Gamma phi) (middleQuotient_odd Gamma phi) hB hrat0
    (bottomCharacter_invariant Gamma phi rho hinv) (by
      intro a ha
      obtain ⟨H, hH, haH, hsquare⟩ := outside_local Gamma phi a ha
      obtain ⟨chi, hchi, hrestriction⟩ := hloc H hH
      exact ⟨preimage Gamma phi H, normalN_le_preimage Gamma phi H, haH, hsquare,
        local_extension Gamma phi rho H chi hchi hrestriction⟩)
  refine ⟨X.val, hX, fun n => ?_⟩
  have h := X.property (normalEquiv Gamma phi n)
  simpa only [normalEquiv_val, bottomCharacter_apply, MulEquiv.symm_apply_apply] using h

end Feit.RationalS3ExtensionR11
