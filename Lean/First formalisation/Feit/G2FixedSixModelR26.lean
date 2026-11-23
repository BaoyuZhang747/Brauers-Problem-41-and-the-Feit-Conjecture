import Feit.G2F8CoefficientActionR26
import Mathlib.GroupTheory.SemidirectProduct

/-! The displayed transvection and actual field Frobenius generate an
embedded C2 × C3 in the concrete SL(2,F8) semidirect Galois group. -/

noncomputable section
namespace Feit.G2FixedSixModelR26
open G2F8CoefficientActionR26

abbrev C2 := Multiplicative (ZMod 2)
abbrev Ambient := SL ⋊[coefficientAction] Galois

def primeParameter : C2 →* Multiplicative F8 where
  toFun a := Multiplicative.ofAdd (algebraMap (ZMod 2) F8 a.toAdd)
  map_one' := by
    change Multiplicative.ofAdd (algebraMap (ZMod 2) F8 0) = 1
    rw [map_zero]
    rfl
  map_mul' a b := by
    change Multiplicative.ofAdd (algebraMap (ZMod 2) F8 (a.toAdd + b.toAdd)) =
      Multiplicative.ofAdd (algebraMap (ZMod 2) F8 a.toAdd +
        algebraMap (ZMod 2) F8 b.toAdd)
    rw [map_add]

def primeTransvection : C2 →* SL := MatrixNormCarrier.unipotentHom.comp primeParameter

theorem primeTransvection_injective : Function.Injective primeTransvection := by
  intro a b h
  have hp := MatrixNormCarrier.unipotent_injective h
  apply Multiplicative.toAdd.injective
  apply (algebraMap (ZMod 2) F8).injective
  exact congrArg Multiplicative.toAdd hp

theorem coefficientAction_primeTransvection (σ : Galois) (a : C2) :
    coefficientAction σ (primeTransvection a) = primeTransvection a := by
  change coefficientAction σ (MatrixNormCarrier.unipotent
    (algebraMap (ZMod 2) F8 a.toAdd)) = _
  rw [coefficientAction_unipotent, σ.commutes]
  rfl

def productEmbedding : C2 × C3 →* Ambient where
  toFun a := ⟨primeTransvection a.1, cyclicEquiv a.2⟩
  map_one' := SemidirectProduct.ext (map_one primeTransvection) (map_one cyclicEquiv)
  map_mul' a b := by
    apply SemidirectProduct.ext
    · change primeTransvection (a.1 * b.1) =
        primeTransvection a.1 * coefficientAction (cyclicEquiv a.2) (primeTransvection b.1)
      rw [coefficientAction_primeTransvection, map_mul]
    · exact map_mul cyclicEquiv a.2 b.2

theorem productEmbedding_injective : Function.Injective productEmbedding := by
  intro a b h
  exact Prod.ext
    (primeTransvection_injective (congrArg (fun x : Ambient => x.left) h))
    (cyclicEquiv.injective (congrArg (fun x : Ambient => x.right) h))

def v : Ambient := SemidirectProduct.inl (primeTransvection (Multiplicative.ofAdd 1))
def z : Ambient := SemidirectProduct.inr frobenius

theorem v_left : v.left = MatrixNormCarrier.unipotent (1 : F8) := by
  change MatrixNormCarrier.unipotent (algebraMap (ZMod 2) F8 1) = _
  rw [map_one]

theorem z_right : z.right = G2F8CoefficientActionR26.frobenius := rfl

theorem productEmbedding_left_generator :
    productEmbedding (Multiplicative.ofAdd 1, 1) = v := by
  apply SemidirectProduct.ext
  · rfl
  · exact map_one cyclicEquiv

theorem productEmbedding_right_generator :
    productEmbedding (1, Multiplicative.ofAdd 1) = z := by
  apply SemidirectProduct.ext
  · exact map_one primeTransvection
  · exact cyclicEquiv_generator

theorem v_order : orderOf v = 2 := by
  calc
    orderOf v = orderOf (primeTransvection (Multiplicative.ofAdd 1)) :=
      orderOf_injective (SemidirectProduct.inl : SL →* Ambient)
        SemidirectProduct.inl_injective _
    _ = orderOf (Multiplicative.ofAdd (1 : ZMod 2)) :=
      orderOf_injective primeTransvection primeTransvection_injective _
    _ = 2 := ZMod.addOrderOf_one 2

theorem z_order : orderOf z = 3 := by
  exact (orderOf_injective (SemidirectProduct.inr : Galois →* Ambient)
    SemidirectProduct.inr_injective frobenius).trans frobenius_order

theorem v_commutes_z : Commute v z := by
  show v * z = z * v
  apply SemidirectProduct.ext
  · simp only [v, z, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, MulAut.one_apply, mul_one, one_mul,
      coefficientAction_primeTransvection]
  · simp [v, z]

def productEquiv : C2 × C3 ≃* productEmbedding.range :=
  MonoidHom.ofInjective productEmbedding_injective

theorem range_card : Nat.card productEmbedding.range = 6 := by
  rw [← Nat.card_congr productEquiv.toEquiv]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_multiplicative, ZMod.card]

end Feit.G2FixedSixModelR26
