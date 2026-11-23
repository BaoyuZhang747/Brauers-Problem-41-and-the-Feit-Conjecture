import Feit.TypeA4PairCorrectedOuterActionR23
import Mathlib.FieldTheory.Finite.Basic

/-! Exact periods and field degree for the SAME corrected matrix action and
its actual outer image. A coefficient period kills the literal correcting
word by the proved fourth-power identity. Primality and characteristic are
derived from the existing exponential characteristic and residue-order
condition; no period or outer-faithfulness premise is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCorrectedFrobeniusOrderR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22 TypeA4PairCorrectedCentralizerArithmeticR23
open TypeA4PairCorrectedOuterActionR23 CyclicAutomorphismAmbient

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]
variable {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) (hp : orderOf (p : ZMod 5) = 4)

include hζ hp in
theorem pow_eq_one_iff_coefficient_period (n m : ℕ) :
    correctedRootFrobenius k p n ^ m = 1 ↔
      iterateFrobeniusEquiv k p m = RingEquiv.refl k := by
  constructor
  · intro hpow
    have ha : (⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩ :
        Subgroup.zpowers (correctedRootFrobenius k p n)) = 1 := Subtype.ext hpow
    have hc : (⟨1, ⟨correctedRootFrobenius k p n ^ m,
        Subgroup.npow_mem_zpowers (correctedRootFrobenius k p n) m⟩⟩ :
        Ambient (correctedRootFrobenius k p n)) = 1 :=
      SemidirectProduct.ext rfl ha
    apply TypeA4PairCoefficientCentralizerR23.coefficient_period_of_centralizes k p n m 1
    rw [hc]
    exact Subgroup.one_mem _
  · intro hF
    obtain ⟨r, hr⟩ := four_dvd_of_coefficient_period k p hζ hp m hF
    have hq : positiveLiftInRootGroup k ^ (n * m) = 1 := by
      rw [hr]
      have hexp : n * (4 * r) = 4 * (n * r) := by ring
      rw [hexp, pow_mul,
        TypeA4PairOddCentralizerNormalCenterR23.positiveLiftInRootGroup_pow_four, one_pow]
    apply MulEquiv.ext
    intro u
    change (correctedRootFrobenius k p n ^ m) u = u
    rw [correctedRootFrobenius_pow_apply, hF, ← iterateFrobeniusEquiv_zero k p,
      coefficientFrobenius_zero, hq, inv_one, one_mul, mul_one]

include hζ hp in
theorem order_eq_frobenius (n : ℕ) :
    orderOf (correctedRootFrobenius k p n) = orderOf (frobeniusEquiv k p) := by
  apply orderOf_eq_orderOf_iff.mpr
  intro m
  simpa only [iterateFrobeniusEquiv_eq_pow, RingAut.one_eq_refl] using
    pow_eq_one_iff_coefficient_period k p hζ hp n m

include hζ hp in
theorem order_eq_degree [Finite k] (n f : ℕ) (hcard : Nat.card k = p ^ f) :
    orderOf (correctedRootFrobenius k p n) = f := by
  have hpc : p.Prime ∧ CharP k p := by
    cases (inferInstance : ExpChar k p) with
    | zero => norm_num at hp
    | prime hprime => exact ⟨hprime, inferInstance⟩
  letI : Fact p.Prime := ⟨hpc.1⟩
  letI : CharP k p := hpc.2
  letI : Fintype k := Fintype.ofFinite k
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hd : Module.finrank (ZMod p) k = f := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    calc
      p ^ Module.finrank (ZMod p) k = Fintype.card k := by
        simpa only [ZMod.card] using
          (Module.card_eq_pow_finrank (K := ZMod p) (V := k)).symm
      _ = p ^ f := by simpa only [Nat.card_eq_fintype_card] using hcard
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k
  have hcoe : (frobeniusEquiv k p : k → k) = (fr : k → k) := by
    funext x
    change x ^ p = x ^ Fintype.card (ZMod p)
    rw [ZMod.card]
  have ho : orderOf (frobeniusEquiv k p) = orderOf fr := by
    apply orderOf_eq_orderOf_iff.mpr
    intro m
    constructor
    · intro h
      ext x
      have hx := congrArg (fun e : k ≃+* k => e x) h
      simpa only [RingAut.coe_pow, AlgEquiv.coe_pow, RingAut.one_apply,
        AlgEquiv.one_apply, hcoe] using hx
    · intro h
      ext x
      have hx := congrArg (fun e : k ≃ₐ[ZMod p] k => e x) h
      simpa only [RingAut.coe_pow, AlgEquiv.coe_pow, RingAut.one_apply,
        AlgEquiv.one_apply, hcoe] using hx
  calc
    orderOf (correctedRootFrobenius k p n) = orderOf (frobeniusEquiv k p) :=
      order_eq_frobenius k p hζ hp n
    _ = orderOf fr := ho
    _ = Module.finrank (ZMod p) k :=
      FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) k
    _ = f := hd

include hζ hp in
theorem outer_order_eq_degree [Finite k] (n f : ℕ) (hcard : Nat.card k = p ^ f) :
    orderOf (outerAutomorphismMap (rootGenerated k) (correctedRootFrobenius k p n)) = f := by
  let a := generatorAut (correctedRootFrobenius k p n)
  calc
    orderOf (outerAutomorphismMap (rootGenerated k) (correctedRootFrobenius k p n)) =
        orderOf (outerHom k p n a) := rfl
    _ = orderOf a := orderOf_injective (outerHom k p n)
      (outerHom_injective k p hζ hp n) a
    _ = orderOf (correctedRootFrobenius k p n) :=
      (orderOf_injective (Subgroup.zpowers (correctedRootFrobenius k p n)).subtype
        Subtype.coe_injective a).symm
    _ = f := order_eq_degree k p hζ hp n f hcard

end Feit.TypeA4PairCorrectedFrobeniusOrderR23
