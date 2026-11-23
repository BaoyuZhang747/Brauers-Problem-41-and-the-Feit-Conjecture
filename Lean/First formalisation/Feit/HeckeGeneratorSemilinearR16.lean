import Feit.CoxeterHeckePresentationR2
import Feit.RationalHeckeSemilinearR2

/-! Commutation with the literal rational Hecke generators propagates to
their whole rational action. The field automorphism fixes rational scalars,
so no fixedness of arbitrary coefficient-field scalars is required. The
actual action presentation and generator equations remain explicit. -/

noncomputable section
namespace Feit.HeckeGeneratorSemilinearR16
open TensorProduct RationalHeckeSemilinearR2

variable {K G V I : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V]
  (M : CoxeterMatrix I) (q : I → ℚ)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ M q ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ)

theorem action_scalar (c : ℚ) (x : V) :
    rationalAction ρ α (algebraMap ℚ _ c) x = algebraMap ℚ K c • x := by
  unfold rationalAction
  rw [← Algebra.TensorProduct.algebraMap_apply',
    IsScalarTower.algebraMap_apply ℚ K _, α.commutes]
  rfl

theorem action_add (a b : CoxeterHeckePresentationR2.Algebra ℚ M q) (x : V) :
    rationalAction ρ α (a + b) x =
      rationalAction ρ α a x + rationalAction ρ α b x := by
  simp only [rationalAction, TensorProduct.tmul_add, map_add,
    Representation.IntertwiningMap.add_toLinearMap, LinearMap.add_apply]

theorem action_mul (a b : CoxeterHeckePresentationR2.Algebra ℚ M q) (x : V) :
    rationalAction ρ α (a * b) x =
      rationalAction ρ α a (rationalAction ρ α b x) := by
  have ht : (1 : K) ⊗ₜ[ℚ] (a * b) =
      ((1 : K) ⊗ₜ[ℚ] a) * ((1 : K) ⊗ₜ[ℚ] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  simp only [rationalAction, ht, map_mul,
    Representation.IntertwiningMap.coe_mul, Module.End.mul_apply]

theorem commutes_of_generators (σ : K ≃+* K) (S : V →ₛₗ[σ.toRingHom] V)
    (hgen : ∀ i x, S (rationalAction ρ α
      (CoxeterHeckePresentationR2.generator ℚ M q i) x) =
      rationalAction ρ α (CoxeterHeckePresentationR2.generator ℚ M q i) (S x))
    (a : CoxeterHeckePresentationR2.Algebra ℚ M q) (x : V) :
    S (rationalAction ρ α a x) = rationalAction ρ α a (S x) := by
  have h : ∀ x, S (rationalAction ρ α a x) = rationalAction ρ α a (S x) := by
    apply CoxeterHeckePresentationR2.generator_induction ℚ M q
      (P := fun a => ∀ x, S (rationalAction ρ α a x) = rationalAction ρ α a (S x))
    · intro c x
      rw [action_scalar, action_scalar, S.map_smulₛₗ,
        RingHom.map_rat_algebraMap σ.toRingHom]
    · exact hgen
    · intro a b ha hb x
      rw [action_add, action_add, map_add, ha, hb]
    · intro a b ha hb x
      rw [action_mul, action_mul, ha, hb]
  exact h x

variable (σ : K ≃+* K)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

theorem fixesRationalAction_of_generators (S : V ≃ₛₗ[σ.toRingHom] V)
    (hgen : ∀ i x, S (rationalAction ρ α
      (CoxeterHeckePresentationR2.generator ℚ M q i) x) =
      rationalAction ρ α (CoxeterHeckePresentationR2.generator ℚ M q i) (S x)) :
    FixesRationalAction ρ α σ S := by
  intro a x
  have h := commutes_of_generators M q ρ α σ S.toLinearMap hgen a (S.symm x)
  change S (rationalAction ρ α a (S.symm x)) = rationalAction ρ α a (S (S.symm x)) at h
  simpa only [LinearEquiv.apply_symm_apply] using h

end Feit.HeckeGeneratorSemilinearR16
