import Feit.CharacterExtensionJoining

/-! The coefficient return of the SAME extension whose two factor
restrictions have already been matched. The graph factor need not be
abelian. The two local return facts are internal native dependencies. -/
noncomputable section
namespace Feit.SplitDProductReturnsR37
open CharacterExtensions
set_option Elab.async false

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  (theta : Irr N) (E1 E2 : Subgroup (A ⧸ N))
  (e : A ⧸ N ≃* E1 × E2)
  (he1 : ∀ x : E1, e (x : A ⧸ N) = (x, 1))
  (he2 : ∀ y : E2, e (y : A ⧸ N) = (1, y))

include he1 he2 in
/-- Local coefficient returns identify one full quotient line on the
original joined extension, retaining its field and graph restrictions. -/
theorem same_extension_return
    (X : CharacterExtensions N theta)
    (hA : BrauerRealisationInput A)
    (hB1 : BrauerRealisationInput (quotientPreimage N E1))
    (hB2 : BrauerRealisationInput (quotientPreimage N E2))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : FixesFieldInCyclotomicClosure theta.field sigma)
    (ell1 : E1 →* ℂˣ)
    (hfield :
      galois (N.subgroupOf (quotientPreimage N E1))
        (normalCharacter N theta _ (le_quotientPreimage N E1)) hB1 sigma
        (by rwa [normalCharacter_field]) (restrictionToPreimage N theta E1 X) =
      ell1.comp (preimageQuotientEquiv N E1).toMonoidHom •
        restrictionToPreimage N theta E1 X)
    (hgraph :
      galois (N.subgroupOf (quotientPreimage N E2))
        (normalCharacter N theta _ (le_quotientPreimage N E2)) hB2 sigma
        (by rwa [normalCharacter_field]) (restrictionToPreimage N theta E2 X) =
      restrictionToPreimage N theta E2 X) :
    ∃ ell : A ⧸ N →* ℂˣ,
      galois N theta hA sigma hfix X = ell • X ∧
      (∀ x : E1, ell (x : A ⧸ N) = ell1 x) ∧
      (∀ y : E2, ell (y : A ⧸ N) = 1) ∧
      ell = (ell1.coprod (1 : E2 →* ℂˣ)).comp e.toMonoidHom := by
  let D := galois N theta hA sigma hfix X
  let ell := difference N theta D X
  have hreturn : ell • X = D := difference_smul N theta D X
  have hr1 : ell.comp (quotientInclusion N (quotientPreimage N E1)) =
      ell1.comp (preimageQuotientEquiv N E1).toMonoidHom := by
    have hd := restriction_difference N theta (quotientPreimage N E1)
      (le_quotientPreimage N E1) D X
    change difference (N.subgroupOf (quotientPreimage N E1))
      (normalCharacter N theta _ (le_quotientPreimage N E1))
      (restriction N theta _ _ (galois N theta hA sigma hfix X))
      (restrictionToPreimage N theta E1 X) =
      ell.comp (quotientInclusion N (quotientPreimage N E1)) at hd
    rw [restriction_galois N theta _ (le_quotientPreimage N E1)
      hA hB1 sigma hfix X] at hd
    change difference (N.subgroupOf (quotientPreimage N E1))
      (normalCharacter N theta _ (le_quotientPreimage N E1))
      (galois (N.subgroupOf (quotientPreimage N E1))
        (normalCharacter N theta _ (le_quotientPreimage N E1)) hB1 sigma
        (by rwa [normalCharacter_field]) (restrictionToPreimage N theta E1 X))
      (restrictionToPreimage N theta E1 X) =
      ell.comp (quotientInclusion N (quotientPreimage N E1)) at hd
    rw [hfield, smul_difference] at hd
    exact hd.symm
  have hr2 : ell.comp (quotientInclusion N (quotientPreimage N E2)) = 1 := by
    have hd := restriction_difference N theta (quotientPreimage N E2)
      (le_quotientPreimage N E2) D X
    change difference (N.subgroupOf (quotientPreimage N E2))
      (normalCharacter N theta _ (le_quotientPreimage N E2))
      (restriction N theta _ _ (galois N theta hA sigma hfix X))
      (restrictionToPreimage N theta E2 X) =
      ell.comp (quotientInclusion N (quotientPreimage N E2)) at hd
    rw [restriction_galois N theta _ (le_quotientPreimage N E2)
      hA hB2 sigma hfix X] at hd
    change difference (N.subgroupOf (quotientPreimage N E2))
      (normalCharacter N theta _ (le_quotientPreimage N E2))
      (galois (N.subgroupOf (quotientPreimage N E2))
        (normalCharacter N theta _ (le_quotientPreimage N E2)) hB2 sigma
        (by rwa [normalCharacter_field]) (restrictionToPreimage N theta E2 X))
      (restrictionToPreimage N theta E2 X) =
      ell.comp (quotientInclusion N (quotientPreimage N E2)) at hd
    rw [hgraph] at hd
    have hone := smul_difference (N.subgroupOf (quotientPreimage N E2))
      (normalCharacter N theta _ (le_quotientPreimage N E2))
      (1 : quotientPreimage N E2 ⧸ N.subgroupOf (quotientPreimage N E2) →* ℂˣ)
      (restrictionToPreimage N theta E2 X)
    have htriv :
        (1 : quotientPreimage N E2 ⧸ N.subgroupOf (quotientPreimage N E2) →* ℂˣ) •
          restrictionToPreimage N theta E2 X = restrictionToPreimage N theta E2 X := by
      apply CharacterExtensions.ext (N.subgroupOf (quotientPreimage N E2))
        (normalCharacter N theta _ (le_quotientPreimage N E2))
      intro b
      simp only [CharacterExtensions.smul_apply, MonoidHom.one_apply, Units.val_one, one_mul]
    rw [htriv] at hone
    exact hd.symm.trans hone
  have hleft (x : E1) : ell (x : A ⧸ N) = ell1 x := by
    have hh := DFunLike.congr_fun hr1 ((preimageQuotientEquiv N E1).symm x)
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← preimageQuotientEquiv_coe, MulEquiv.apply_symm_apply] using hh
  have hright (y : E2) : ell (y : A ⧸ N) = 1 := by
    have hh := DFunLike.congr_fun hr2 ((preimageQuotientEquiv N E2).symm y)
    simpa only [MonoidHom.comp_apply, ← preimageQuotientEquiv_coe,
      MulEquiv.apply_symm_apply, MonoidHom.one_apply] using hh
  refine ⟨ell, hreturn.symm, hleft, hright, ?_⟩
  apply MonoidHom.ext
  intro q
  let x : E1 := (e q).1
  let y : E2 := (e q).2
  have hq : q = (x : A ⧸ N) * (y : A ⧸ N) := by
    apply e.injective
    rw [map_mul, he1, he2]
    exact Prod.ext (by simp [x]) (by simp [y])
  calc
    ell q = ell (x : A ⧸ N) * ell (y : A ⧸ N) := by rw [hq, map_mul]
    _ = ell1 x := by rw [hleft, hright, mul_one]
    _ = ((ell1.coprod (1 : E2 →* ℂˣ)).comp e.toMonoidHom) q := by
      change ell1 x = ell1 (e q).1 * (1 : E2 →* ℂˣ) (e q).2
      exact (mul_one (ell1 x)).symm

end Feit.SplitDProductReturnsR37
