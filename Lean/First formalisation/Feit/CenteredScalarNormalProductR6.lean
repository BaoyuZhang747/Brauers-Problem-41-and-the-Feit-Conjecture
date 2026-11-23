import Feit.CenteredScalarCentralizerPairR6
import Feit.CenteredUnitaryScalarPairR6
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The actual normal subgroup of the scalar-block product is the product of
the actual centered factor normal subgroups. The original theta and normalized
finite sum consequently factor for products of factor functions. This does
not assert that a shifted ambient character has such a product expression. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.CenteredScalarNormalProductR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3

namespace Linear
open CenteredScalarCentralizerPairR6
variable (F : Type) [Field F] [Finite F]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

def normalProductEquiv : productNormal F lengths s₀ ≃*
    (∀ a : Weight (color lengths s₀),
      CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ a)) where
  toFun u a := normalCoordinate F lengths s₀ a u
  invFun v := ⟨fun a => (v a).val,
    (mem_productNormal_iff F lengths s₀ _).mpr (fun a => (v a).property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv v := by funext a; exact Subtype.ext rfl
  map_mul' _ _ := rfl

local instance : Fintype (productNormal F lengths s₀) := Fintype.ofFinite _
local instance (a : Weight (color lengths s₀)) :
    Fintype (CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ a)) := Fintype.ofFinite _

theorem card_productNormal : Nat.card (productNormal F lengths s₀) =
    ∏ a : Weight (color lengths s₀),
      Nat.card (CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ a)) := by
  rw [Nat.card_congr (normalProductEquiv F lengths s₀).toEquiv]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem theta_sum_product
    (f : ∀ a : Weight (color lengths s₀),
      CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ a) → ℂ) :
    (∑ u : productNormal F lengths s₀, (productTheta F lengths s₀ p u⁻¹ : ℂ) *
      ∏ a, f a (normalCoordinate F lengths s₀ a u)) =
      ∏ a, ∑ v : CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ a),
        (CenteredUnipotentHeisenbergR2.theta F (fiberLengths lengths s₀ a) p v⁻¹ : ℂ) * f a v := by
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (normalProductEquiv F lengths s₀).toEquiv
  intro u
  simp only [productTheta, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Units.coe_prod]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [map_inv (normalCoordinate F lengths s₀ a)]
  rfl

theorem theta_average_product
    (f : ∀ a : Weight (color lengths s₀),
      CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ a) → ℂ) :
    (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
      ∑ u : productNormal F lengths s₀, (productTheta F lengths s₀ p u⁻¹ : ℂ) *
        ∏ a, f a (normalCoordinate F lengths s₀ a u) =
      ∏ a, (Nat.card (CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ a)) : ℂ)⁻¹ *
        ∑ v : CenteredUnipotentHeisenbergR2.normal F (fiberLengths lengths s₀ a),
          (CenteredUnipotentHeisenbergR2.theta F (fiberLengths lengths s₀ a) p v⁻¹ : ℂ) * f a v := by
  rw [theta_sum_product, card_productNormal, Finset.prod_mul_distrib]
  simp only [Nat.cast_prod, Finset.prod_inv_distrib]

end Linear

namespace Unitary
open CenteredUnitaryScalarPairR6
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

def normalProductEquiv : productNormal F K hquad lengths s₀ ≃*
    (∀ a : Weight (color lengths s₀),
      CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a)) where
  toFun u a := normalCoordinate F K hquad lengths s₀ a u
  invFun v := ⟨fun a => (v a).val,
    (mem_productNormal_iff F K hquad lengths s₀ _).mpr (fun a => (v a).property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv v := by funext a; exact Subtype.ext rfl
  map_mul' _ _ := rfl

local instance : Finite (ProductFirst F K hquad lengths s₀) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Fintype (productNormal F K hquad lengths s₀) := Fintype.ofFinite _
local instance (a : Weight (color lengths s₀)) :
    Fintype (CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact Fintype.ofFinite _

theorem card_productNormal : Nat.card (productNormal F K hquad lengths s₀) =
    ∏ a : Weight (color lengths s₀),
      Nat.card (CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a)) := by
  rw [Nat.card_congr (normalProductEquiv F K hquad lengths s₀).toEquiv]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem theta_sum_product
    (f : ∀ a : Weight (color lengths s₀),
      CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a) → ℂ) :
    (∑ u : productNormal F K hquad lengths s₀,
      (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) *
        ∏ a, f a (normalCoordinate F K hquad lengths s₀ a u)) =
      ∏ a, ∑ v : CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a),
        (CenteredUnitaryThetaRadicalR3.theta F K hquad (fiberLengths lengths s₀ a) p v⁻¹ : ℂ) * f a v := by
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (normalProductEquiv F K hquad lengths s₀).toEquiv
  intro u
  simp only [productTheta, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Units.coe_prod]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [map_inv (normalCoordinate F K hquad lengths s₀ a)]
  rfl

theorem theta_average_product
    (f : ∀ a : Weight (color lengths s₀),
      CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a) → ℂ) :
    (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
      ∑ u : productNormal F K hquad lengths s₀,
        (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) *
          ∏ a, f a (normalCoordinate F K hquad lengths s₀ a u) =
      ∏ a, (Nat.card (CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a)) : ℂ)⁻¹ *
        ∑ v : CenteredUnitaryThetaRadicalR3.normal F K hquad (fiberLengths lengths s₀ a),
          (CenteredUnitaryThetaRadicalR3.theta F K hquad (fiberLengths lengths s₀ a) p v⁻¹ : ℂ) * f a v := by
  rw [theta_sum_product, card_productNormal, Finset.prod_mul_distrib]
  simp only [Nat.cast_prod, Finset.prod_inv_distrib]

end Unitary
end Feit.CenteredScalarNormalProductR6
