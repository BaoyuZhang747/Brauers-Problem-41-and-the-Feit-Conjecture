import Feit.CyclicAutomorphismAmbient
import Feit.CharacterTypes
import Feit.CharacterTransport

/-! Transport of the prescribed ordinary character into N semidirect <phi>.
Invariance under the single given automorphism implies actual invariance under
the full ambient group, by its cyclic action and inner character invariance. -/

noncomputable section
namespace Feit.CyclicAutomorphismAmbient

variable {N : Type*} [Group N] (φ : MulAut N) (χ : Irr N)

def normalCharacter : Irr (normal φ) :=
  Irr.ofOrdinary (χ.realization.pullback
    (normalEquiv φ).symm.toMonoidHom (normalEquiv φ).symm.surjective)

@[simp] theorem normalCharacter_apply (x : normal φ) :
    normalCharacter φ χ x = χ ((normalEquiv φ).symm x) := by
  change χ.realization.character ((normalEquiv φ).symm x) = _
  rw [χ.realization_character]

@[simp] theorem normalCharacter_field : (normalCharacter φ χ).field = χ.field :=
  (χ.realization.pullback_field (normalEquiv φ).symm.toMonoidHom
    (normalEquiv φ).symm.surjective).trans χ.realization_field

/-- The actual subgroup of automorphisms preserving the prescribed trace. -/
def characterStabilizer : Subgroup (MulAut N) where
  carrier := {a | ∀ n, χ (a n) = χ n}
  one_mem' := by intro n; rfl
  mul_mem' := by
    intro a b ha hb n
    exact (ha (b n)).trans (hb n)
  inv_mem' := by
    intro a ha n
    simpa using (ha (a⁻¹ n)).symm

theorem character_zpowers_invariant (hinv : ∀ n, χ (φ n) = χ n)
    (q : Subgroup.zpowers φ) (n : N) : χ (q.val n) = χ n := by
  exact (Subgroup.zpowers_le_of_mem (H := characterStabilizer χ) hinv q.property) n

theorem normalEquiv_conjugation (a : Ambient φ) (n : N) :
    (normalEquiv φ).symm (conjugationAction (normal φ) a (normalEquiv φ n)) =
      a.left * (a.right.val n) * a.left⁻¹ := by
  change (a * SemidirectProduct.inl n * a⁻¹).left = _
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]

theorem normalCharacter_invariant (hinv : ∀ n, χ (φ n) = χ n)
    (a : Ambient φ) (x : normal φ) :
    normalCharacter φ χ (conjugationAction (normal φ) a x) = normalCharacter φ χ x := by
  obtain ⟨n, rfl⟩ := (normalEquiv φ).surjective x
  rw [normalCharacter_apply, normalEquiv_conjugation, Irr.apply_conj,
    character_zpowers_invariant φ χ hinv, normalCharacter_apply,
    MulEquiv.symm_apply_apply]

end Feit.CyclicAutomorphismAmbient
