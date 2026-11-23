import Feit.RationalHeckeSemilinearR2
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! A semilinear intertwiner constructs a full target commutant realization.
Inverse coefficient transport on the scalar tensor factor cancels conjugation
on complex scalars. No second realization or operator-matching law is assumed. -/

noncomputable section
open scoped TensorProduct
namespace Feit.SemilinearCommutantRealizationR22
open Representation

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (rho : Representation ℂ G V) (tau : Representation ℂ G W) (σ : ℂ ≃+* ℂ)

local instance (γ : ℂ ≃+* ℂ) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : ℂ ≃+* ℂ) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ

variable (E : V ≃ₛₗ[σ.toRingHom] W)
  (hE : ∀ g x, E (rho g x) = tau g (E x))

include hE in
theorem inverse_intertwines (g : G) (y : W) :
    E.symm (tau g y) = rho g (E.symm y) := by
  apply E.injective
  rw [E.apply_symm_apply, hE, E.apply_symm_apply]

def conjugate (a : IntertwiningMap rho rho) : IntertwiningMap tau tau where
  toLinearMap := E.conjRingEquiv a.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro y
    change E (a (E.symm (tau g y))) = tau g (E (a (E.symm y)))
    rw [inverse_intertwines rho tau σ E hE, a.isIntertwining, hE]

/-- Restriction of the literal semilinear conjugation to both full commutants. -/
def commutantEquiv : IntertwiningMap rho rho ≃+* IntertwiningMap tau tau where
  toFun := conjugate rho tau σ E hE
  invFun := conjugate tau rho σ.symm E.symm (inverse_intertwines rho tau σ E hE)
  left_inv a := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change E.symm (E (a (E.symm (E x)))) = a x
    rw [E.symm_apply_apply, E.symm_apply_apply]
  right_inv a := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change E (E.symm (a (E (E.symm x)))) = a x
    rw [E.apply_symm_apply, E.apply_symm_apply]
  map_add' a b := by
    apply IntertwiningMap.ext
    exact map_add E.conjRingEquiv a.toLinearMap b.toLinearMap
  map_mul' a b := by
    apply IntertwiningMap.ext
    exact map_mul E.conjRingEquiv a.toLinearMap b.toLinearMap

theorem commutantEquiv_apply (a : IntertwiningMap rho rho) (y : W) :
    commutantEquiv rho tau σ E hE a y = E (a (E.symm y)) := rfl

theorem commutantEquiv_smul (c : ℂ) (a : IntertwiningMap rho rho) :
    commutantEquiv rho tau σ E hE (c • a) =
      σ c • commutantEquiv rho tau σ E hE a := by
  apply IntertwiningMap.ext
  exact E.conj.map_smulₛₗ c a.toLinearMap

variable (A : Type*) [Semiring A] [Algebra ℚ A]

/-- Only the scalar factor is changed, by the inverse coefficient automorphism. -/
def coefficientTensor : ℂ ⊗[ℚ] A ≃ₐ[ℚ] ℂ ⊗[ℚ] A :=
  Algebra.TensorProduct.congr σ.symm.toRatAlgEquiv (AlgEquiv.refl : A ≃ₐ[ℚ] A)

theorem coefficientTensor_tmul (c : ℂ) (a : A) :
    coefficientTensor σ A (c ⊗ₜ[ℚ] a) = σ.symm c ⊗ₜ[ℚ] a := rfl

variable (α : ℂ ⊗[ℚ] A ≃ₐ[ℂ] IntertwiningMap rho rho)

/-- The target complex realization is constructed from the same source realization. -/
def realization : ℂ ⊗[ℚ] A ≃ₐ[ℂ] IntertwiningMap tau tau where
  __ := (coefficientTensor σ A).toRingEquiv.trans
    (α.toRingEquiv.trans (commutantEquiv rho tau σ E hE))
  commutes' c := by
    change commutantEquiv rho tau σ E hE
      (α (coefficientTensor σ A (c ⊗ₜ[ℚ] (1 : A)))) = c • 1
    rw [coefficientTensor_tmul]
    have hα : α (σ.symm c ⊗ₜ[ℚ] (1 : A)) = σ.symm c • 1 :=
      α.commutes (σ.symm c)
    rw [hα, commutantEquiv_smul, map_one, σ.apply_symm_apply]

theorem realization_tmul (c : ℂ) (a : A) (y : W) :
    realization rho tau σ E hE A α (c ⊗ₜ[ℚ] a) y =
      E (α (σ.symm c ⊗ₜ[ℚ] a) (E.symm y)) := rfl

/-- Every rational operator, hence every rational Hecke generator, transports. -/
theorem rationalAction_transport (a : A) (x : V) :
    E (RationalHeckeSemilinearR2.rationalAction rho α a x) =
      RationalHeckeSemilinearR2.rationalAction tau
        (realization rho tau σ E hE A α) a (E x) := by
  change E (α (1 ⊗ₜ[ℚ] a) x) =
    realization rho tau σ E hE A α (1 ⊗ₜ[ℚ] a) (E x)
  rw [realization_tmul, map_one, E.symm_apply_apply]

end Feit.SemilinearCommutantRealizationR22
