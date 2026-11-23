import Feit.TypeA4PairRationalRootPairingR21
import Feit.TypeA4PairActualWeylR21

/-! The SAME rational root pairing has the scalar extensions of the actual
integral reflections. Its Weyl words retain the original root indices and
chronological convention, with no supplied identification or finite-group lift. -/
noncomputable section
open scoped TensorProduct
namespace Feit.TypeA4PairRationalWeylR21
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRationalRootPairingR21 TypeA4PairQuarterTurnR20
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4QuarterTurnWordCertificateR20
open TypeA4PairPositiveLiftR20 TypeA4PairPositiveLiftReflectionWordR20

def scalarWeight : (glued ≃ₗ[ℤ] glued) →* (V ≃ₗ[ℚ] V) where
  toFun e := e.baseChange ℤ ℚ glued glued
  map_one' := LinearEquiv.baseChange_one ℤ ℚ glued
  map_mul' e f := LinearEquiv.baseChange_mul ℤ ℚ glued e f

theorem scalarWeight_tmul (e : glued ≃ₗ[ℤ] glued) (a : ℚ) (x : glued) :
    scalarWeight e (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] e x := rfl

theorem scalarWeight_injective : Function.Injective scalarWeight := by
  intro e f h
  apply LinearEquiv.ext
  intro x
  apply rootMap_injective
  exact congrArg (fun g : V ≃ₗ[ℚ] V => g (rootMap x)) h

theorem reflection_rootMap (r : Root) (x : glued) :
    pairing.reflection r (rootMap x) = rootMap (datum.reflection r x) := by
  rw [RootPairing.reflection_apply]
  change rootMap x - corootQ r (rootMap x) • rootMap r.val =
    rootMap (x - pairingHom r.val x • r.val)
  rw [corootQ_rootMap, map_sub, map_zsmul, Int.cast_smul_eq_zsmul]

theorem reflection_tmul (r : Root) (a : ℚ) (x : glued) :
    pairing.reflection r (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] datum.reflection r x := by
  have ht (y : glued) : a ⊗ₜ[ℤ] y = a • rootMap y := by
    change a ⊗ₜ[ℤ] y = a • ((1 : ℚ) ⊗ₜ[ℤ] y)
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht x, map_smul, reflection_rootMap, ← ht]

theorem reflection_eq_scalarWeight (r : Root) :
    pairing.reflection r = scalarWeight (datum.reflection r) := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => exact reflection_tmul r a x
  | add x y hx hy => simp only [map_add, hx, hy]

def weight : pairing.weylGroup →* (V ≃ₗ[ℚ] V) :=
  (RootPairing.Equiv.weightHom pairing).domRestrict pairing.weylGroup

theorem weight_injective : Function.Injective weight := by
  intro x y h
  apply Subtype.ext
  exact RootPairing.Equiv.weightHom_injective pairing h

def simpleWeyl (i : Fin 8) : pairing.weylGroup :=
  RootPairing.weylGroup.ofIdx pairing (basisRoot i)

theorem weight_simpleWeyl (i : Fin 8) :
    weight (simpleWeyl i) = scalarWeight (simpleReflection i) := by
  change (RootPairing.Equiv.reflection pairing (basisRoot i)).weightEquiv = _
  rw [RootPairing.Equiv.reflection_weightEquiv, reflection_eq_scalarWeight,
    basisRoot_reflection]

def wordWeyl (w : List (Fin 8)) : pairing.weylGroup :=
  (w.reverse.map simpleWeyl).prod

theorem wordWeyl_cons (i : Fin 8) (w : List (Fin 8)) :
    wordWeyl (i :: w) = wordWeyl w * simpleWeyl i := by
  simp [wordWeyl, List.reverse_cons, List.map_append, List.prod_append]

theorem weight_wordWeyl (w : List (Fin 8)) :
    weight (wordWeyl w) = scalarWeight (wordAction w) := by
  induction w with
  | nil => simp [wordWeyl, wordAction]
  | cons i w ih =>
    rw [wordWeyl_cons, map_mul, ih, weight_simpleWeyl, wordAction_cons, map_mul]

theorem weight_wordWeyl_integral (w : List (Fin 8)) :
    weight (wordWeyl w) = scalarWeight
      (TypeA4PairActualWeylR21.weight (TypeA4PairActualWeylR21.wordWeyl w)) := by
  rw [TypeA4PairActualWeylR21.weight_wordWeyl, weight_wordWeyl]

def quarterTurnWeyl : pairing.weylGroup := wordWeyl reflectionWord

theorem weight_quarterTurnWeyl :
    weight quarterTurnWeyl = scalarWeight
      (TypeA4PairActualWeylR21.weight TypeA4PairActualWeylR21.quarterTurnWeyl) :=
  weight_wordWeyl_integral reflectionWord

theorem quarterTurnWeyl_tmul (a : ℚ) (x : glued) :
    weight quarterTurnWeyl (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] gluedQuarterTurn x := by
  rw [weight_quarterTurnWeyl, TypeA4PairActualWeylR21.weight_quarterTurnWeyl]
  rfl

def positiveWeyl : pairing.weylGroup := quarterTurnWeyl * wordWeyl reversalWord

theorem weight_positiveWeyl :
    weight positiveWeyl = scalarWeight
      (TypeA4PairActualWeylR21.weight TypeA4PairActualWeylR21.positiveWeyl) := by
  calc
    weight positiveWeyl = weight quarterTurnWeyl * weight (wordWeyl reversalWord) :=
      weight.map_mul quarterTurnWeyl (wordWeyl reversalWord)
    _ = scalarWeight (TypeA4PairActualWeylR21.weight
          TypeA4PairActualWeylR21.quarterTurnWeyl) *
        scalarWeight (TypeA4PairActualWeylR21.weight
          (TypeA4PairActualWeylR21.wordWeyl reversalWord)) :=
      congrArg₂ (fun x y : V ≃ₗ[ℚ] V => x * y) weight_quarterTurnWeyl
        (weight_wordWeyl_integral reversalWord)
    _ = scalarWeight (TypeA4PairActualWeylR21.weight
          TypeA4PairActualWeylR21.quarterTurnWeyl *
        TypeA4PairActualWeylR21.weight (TypeA4PairActualWeylR21.wordWeyl reversalWord)) :=
      (scalarWeight.map_mul _ _).symm
    _ = scalarWeight (TypeA4PairActualWeylR21.weight
          TypeA4PairActualWeylR21.positiveWeyl) :=
      congrArg scalarWeight (TypeA4PairActualWeylR21.weight.map_mul
        TypeA4PairActualWeylR21.quarterTurnWeyl
        (TypeA4PairActualWeylR21.wordWeyl reversalWord)).symm

theorem weight_positiveWeyl_pow (n : ℕ) :
    weight (positiveWeyl ^ n) = scalarWeight
      (TypeA4PairActualWeylR21.weight (TypeA4PairActualWeylR21.positiveWeyl ^ n)) := by
  simp only [map_pow, weight_positiveWeyl]

theorem positiveWeyl_pow_tmul (n : ℕ) (a : ℚ) (x : glued) :
    weight (positiveWeyl ^ n) (a ⊗ₜ[ℤ] x) =
      a ⊗ₜ[ℤ] (gluedPositiveLift.toEquiv ^ n) x := by
  rw [weight_positiveWeyl_pow, scalarWeight_tmul, map_pow,
    TypeA4PairActualWeylR21.weight_positiveWeyl,
    TypeA4PairPositiveWeylFrobeniusR21.linear_power_apply]

theorem quarterTurnWeyl_four : quarterTurnWeyl ^ 4 = 1 := by
  apply weight_injective
  have h : weight (quarterTurnWeyl ^ 4) = scalarWeight
      (TypeA4PairActualWeylR21.weight (TypeA4PairActualWeylR21.quarterTurnWeyl ^ 4)) := by
    simp only [map_pow, weight_quarterTurnWeyl]
  rw [h, TypeA4PairActualWeylR21.quarterTurnWeyl_four]
  simp only [map_one]

theorem positiveWeyl_four : positiveWeyl ^ 4 = 1 := by
  apply weight_injective
  rw [weight_positiveWeyl_pow, TypeA4PairActualWeylR21.positiveWeyl_four]
  simp only [map_one]

theorem positiveWeyl_square_ne_one : positiveWeyl ^ 2 ≠ 1 := by
  intro h
  have hw := congrArg weight h
  rw [weight_positiveWeyl_pow, map_one] at hw
  apply TypeA4PairActualWeylR21.positiveWeyl_square_ne_one
  apply TypeA4PairActualWeylR21.weight_injective
  apply scalarWeight_injective
  simpa only [map_one] using hw

theorem positiveWeyl_order : orderOf positiveWeyl = 4 := by
  have h : orderOf positiveWeyl = (2 : ℕ) ^ (1 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using positiveWeyl_square_ne_one)
      (by simpa using positiveWeyl_four)
  simpa using h

end Feit.TypeA4PairRationalWeylR21
