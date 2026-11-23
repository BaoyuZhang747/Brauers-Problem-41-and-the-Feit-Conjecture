import Feit.SemilinearCommutantRealizationR22

/-! The actual normalizing operator induces an algebra automorphism of the
same full commutant. Precomposition by the original group automorphism changes
only the intertwining law, not the underlying linear maps. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalNormalizerCommutantR50
open Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (rho : Representation ℂ G V) (delta : MulAut G)

private def forgetPullbackMap
    (T : IntertwiningMap (rho.comp delta.toMonoidHom) (rho.comp delta.toMonoidHom)) :
    IntertwiningMap rho rho where
  toLinearMap := T.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    have ht := IntertwiningMap.isIntertwining
      (rho.comp delta.toMonoidHom) (rho.comp delta.toMonoidHom) T (delta.symm g) x
    change T (rho (delta (delta.symm g)) x) =
      rho (delta (delta.symm g)) (T x) at ht
    change T (rho g x) = rho g (T x)
    simpa only [delta.apply_symm_apply] using ht

private def addPullbackMap (T : IntertwiningMap rho rho) :
    IntertwiningMap (rho.comp delta.toMonoidHom) (rho.comp delta.toMonoidHom) where
  toLinearMap := T.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact IntertwiningMap.isIntertwining rho rho T (delta g) x

/-- The two full commutants have identical underlying linear operators. -/
def pullbackForget :
    IntertwiningMap (rho.comp delta.toMonoidHom) (rho.comp delta.toMonoidHom)
      ≃ₐ[ℂ] IntertwiningMap rho rho where
  toFun := forgetPullbackMap rho delta
  invFun := addPullbackMap rho delta
  left_inv T := by apply IntertwiningMap.ext; rfl
  right_inv T := by apply IntertwiningMap.ext; rfl
  map_add' T U := by apply IntertwiningMap.ext; rfl
  map_mul' T U := by apply IntertwiningMap.ext; rfl
  commutes' c := by apply IntertwiningMap.ext; rfl

@[simp] theorem pullbackForget_apply
    (T : IntertwiningMap (rho.comp delta.toMonoidHom) (rho.comp delta.toMonoidHom))
    (x : V) : pullbackForget rho delta T x = T x := rfl

variable (E : V ≃ₗ[ℂ] V)
  (hE : ∀ g x, E (rho g x) = rho (delta g) (E x))

/-- Conjugation by the SAME original normalizing operator. -/
def normalizerEquiv : IntertwiningMap rho rho ≃ₐ[ℂ] IntertwiningMap rho rho where
  __ := (SemilinearCommutantRealizationR22.commutantEquiv rho
    (rho.comp delta.toMonoidHom) (RingEquiv.refl ℂ) E hE).trans
      (pullbackForget rho delta).toRingEquiv
  commutes' c := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change E (c • E.symm x) = c • x
    rw [E.map_smul, E.apply_symm_apply]

theorem normalizerEquiv_apply (T : IntertwiningMap rho rho) (x : V) :
    normalizerEquiv rho delta E hE T x = E (T (E.symm x)) := rfl

theorem normalizerEquiv_toLinearMap (T : IntertwiningMap rho rho) :
    (normalizerEquiv rho delta E hE T).toLinearMap =
      E.toLinearMap * T.toLinearMap * E.symm.toLinearMap := rfl

set_option pp.maxSteps 20000 in
#check pullbackForget
set_option pp.maxSteps 20000 in
#check normalizerEquiv
set_option pp.maxSteps 20000 in
#check normalizerEquiv_apply
set_option pp.maxSteps 20000 in
#check normalizerEquiv_toLinearMap
end Feit.B3OriginalNormalizerCommutantR50
