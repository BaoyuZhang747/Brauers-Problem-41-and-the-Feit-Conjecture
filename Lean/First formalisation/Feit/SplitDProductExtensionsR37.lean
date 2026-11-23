import Feit.CharacterExtensionJoining

/-! The simultaneous extension choice in the split-D unipotent argument.
The graph factor may be nonabelian. The actual quotient product coordinates
and the given original ambient extension are retained throughout. -/
noncomputable section
namespace Feit.SplitDProductExtensionsR37
open CharacterExtensions
set_option Elab.async false

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (E1 E2 : Subgroup (A ⧸ N))
  (e : A ⧸ N ≃* E1 × E2)
  (he1 : ∀ x : E1, e (x : A ⧸ N) = (x, 1))
  (he2 : ∀ y : E2, e (y : A ⧸ N) = (1, y))

include e he1 he2 in
/-- One quotient twist of the given ambient extension has both prescribed
factor restrictions, including when the graph factor is nonabelian. -/
theorem exists_twist_restrictions (X : CharacterExtensions N theta)
    (Y1 : OnPreimage N theta E1) (Y2 : OnPreimage N theta E2) :
    ∃ ell : A ⧸ N →* ℂˣ,
      restrictionToPreimage N theta E1 (ell • X) = Y1 ∧
      restrictionToPreimage N theta E2 (ell • X) = Y2 := by
  obtain ⟨t1, ht1, _⟩ := CharacterExtensions.existsUnique_twist _ _
    (restrictionToPreimage N theta E1 X) Y1
  obtain ⟨t2, ht2, _⟩ := CharacterExtensions.existsUnique_twist _ _
    (restrictionToPreimage N theta E2 X) Y2
  let e1 := preimageQuotientEquiv N E1
  let e2 := preimageQuotientEquiv N E2
  let b1 := t1.comp e1.symm.toMonoidHom
  let b2 := t2.comp e2.symm.toMonoidHom
  let ell := (b1.coprod b2).comp e.toMonoidHom
  have hl1 : ell.comp (quotientInclusion N (quotientPreimage N E1)) = t1 := by
    apply MonoidHom.ext
    intro q
    change ell (quotientInclusion N (quotientPreimage N E1) q) = t1 q
    rw [← preimageQuotientEquiv_coe]
    change (b1.coprod b2) (e (e1 q : A ⧸ N)) = t1 q
    rw [he1]
    change b1 (e1 q) * b2 1 = t1 q
    rw [map_one, mul_one]
    exact congrArg t1 (e1.symm_apply_apply q)
  have hl2 : ell.comp (quotientInclusion N (quotientPreimage N E2)) = t2 := by
    apply MonoidHom.ext
    intro q
    change ell (quotientInclusion N (quotientPreimage N E2) q) = t2 q
    rw [← preimageQuotientEquiv_coe]
    change (b1.coprod b2) (e (e2 q : A ⧸ N)) = t2 q
    rw [he2]
    change b1 1 * b2 (e2 q) = t2 q
    rw [map_one, one_mul]
    exact congrArg t2 (e2.symm_apply_apply q)
  refine ⟨ell, ?_, ?_⟩
  · change restriction N theta _ _ (ell • X) = Y1
    rw [restriction_smul, hl1]
    exact ht1
  · change restriction N theta _ _ (ell • X) = Y2
    rw [restriction_smul, hl2]
    exact ht2
end Feit.SplitDProductExtensionsR37
