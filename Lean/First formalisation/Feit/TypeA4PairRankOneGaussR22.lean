import Feit.TypeA4PairRankOneUnitCalculusR22
import Mathlib.Tactic.FieldSimp

/-! Gauss multiplication for the original rank-one matrix units. The unit
form is valid over a commutative ring; the field form has its denominator
condition explicit and includes the zero opposite-parameter case. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneGaussR22
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairTorusMatricesR21 TypeA4PairCorootTorusR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRankOneUnitCalculusR22

attribute [local instance] rootFintype

theorem unit_gauss (k : Type*) [CommRing k] (i : Fin 8) (v b : kˣ) :
    rootHom k i (Multiplicative.ofAdd (v.val - b.val)) *
        oppositeRootHom k i (Multiplicative.ofAdd (b⁻¹).val) =
      oppositeRootHom k i (Multiplicative.ofAdd (v⁻¹).val) *
        corootUnit k (basisRoot i) (v * b⁻¹) *
          rootHom k i (Multiplicative.ofAdd (b.val - b.val ^ 2 * (v⁻¹).val)) := by
  let X : k → (Matrix Index Index k)ˣ := fun a => rootHom k i (Multiplicative.ofAdd a)
  let Y : k → (Matrix Index Index k)ˣ := fun a => oppositeRootHom k i (Multiplicative.ofAdd a)
  let N := rankOneUnit k i
  let H := corootUnit k (basisRoot i)
  have hX (a c : k) : X (a + c) = X a * X c := by
    change rootHom k i (Multiplicative.ofAdd (a + c)) = _
    rw [ofAdd_add, map_mul]
  have hx : X (v.val - b.val) * X b.val = X v.val := by
    rw [← hX, sub_add_cancel]
  have hy : Y (b⁻¹).val = X b.val * (N b)⁻¹ * X b.val :=
    oppositeRootHom_unit_decomposition k i b
  have hv : X v.val = Y (v⁻¹).val * N v * Y (v⁻¹).val :=
    rootHom_unit_decomposition k i v
  have ht : Y (v⁻¹).val * (N b)⁻¹ =
      (N b)⁻¹ * X (-(b.val ^ 2 * (v⁻¹).val)) :=
    oppositeRootHom_rankOneUnit_inv k i b (v⁻¹).val
  have hn : N v * (N b)⁻¹ = H (v * b⁻¹) := rankOneUnit_ratio k i v b
  have hs : -(b.val ^ 2 * (v⁻¹).val) + b.val =
      b.val - b.val ^ 2 * (v⁻¹).val := by ring
  change X (v.val - b.val) * Y (b⁻¹).val =
    Y (v⁻¹).val * H (v * b⁻¹) * X (b.val - b.val ^ 2 * (v⁻¹).val)
  calc
    X (v.val - b.val) * Y (b⁻¹).val = X v.val * (N b)⁻¹ * X b.val := by
      rw [hy, ← mul_assoc, ← mul_assoc, hx]
    _ = (Y (v⁻¹).val * N v * Y (v⁻¹).val) * (N b)⁻¹ * X b.val := by rw [hv]
    _ = Y (v⁻¹).val * N v * (Y (v⁻¹).val * (N b)⁻¹) * X b.val := by
      simp only [mul_assoc]
    _ = Y (v⁻¹).val * (N v * (N b)⁻¹) *
        (X (-(b.val ^ 2 * (v⁻¹).val)) * X b.val) := by
      rw [ht]
      simp only [mul_assoc]
    _ = _ := by rw [hn, ← hX, hs]

theorem gauss (k : Type*) [Field k] (i : Fin 8) (s t : k) (hu : 1 + s * t ≠ 0) :
    rootHom k i (Multiplicative.ofAdd s) * oppositeRootHom k i (Multiplicative.ofAdd t) =
      oppositeRootHom k i (Multiplicative.ofAdd (t / (1 + s * t))) *
        corootUnit k (basisRoot i) (Units.mk0 (1 + s * t) hu) *
          rootHom k i (Multiplicative.ofAdd (s / (1 + s * t))) := by
  by_cases ht : t = 0
  · subst t
    have ha : Units.mk0 (1 + s * 0) hu = (1 : kˣ) := by
      apply Units.ext
      simp
    have hh : corootUnit k (basisRoot i) 1 = 1 := by
      rw [corootUnit, corootPoint_one, torusUnit_zero]
    rw [ha, hh]
    simp only [mul_zero, add_zero, zero_div, div_one]
    change rootHom k i (Multiplicative.ofAdd s) * oppositeRootHom k i 1 =
      oppositeRootHom k i 1 * 1 * rootHom k i (Multiplicative.ofAdd s)
    simp only [map_one, mul_one, one_mul]
  · let a : kˣ := Units.mk0 (1 + s * t) hu
    let b : kˣ := (Units.mk0 t ht)⁻¹
    let v : kˣ := a * b
    have hleft : v.val - b.val = s := by
      change (1 + s * t) * t⁻¹ - t⁻¹ = s
      field_simp [ht]
      ring
    have hbinv : (b⁻¹).val = t := by simp [b]
    have hvinv : (v⁻¹).val = t / (1 + s * t) := by
      simp [v, a, b, mul_inv_rev, div_eq_mul_inv]
    have hlast : b.val - b.val ^ 2 * (v⁻¹).val = s / (1 + s * t) := by
      change t⁻¹ - t⁻¹ ^ 2 * (t * (1 + s * t)⁻¹) = s / (1 + s * t)
      have hu' : 1 + t * s ≠ 0 := by simpa only [mul_comm] using hu
      field_simp [ht, hu, hu']
      ring
    have hratio : v * b⁻¹ = a := by simp [v]
    have h := unit_gauss k i v b
    rw [hleft, hbinv, hlast, hvinv, hratio] at h
    exact h

end Feit.TypeA4PairRankOneGaussR22
