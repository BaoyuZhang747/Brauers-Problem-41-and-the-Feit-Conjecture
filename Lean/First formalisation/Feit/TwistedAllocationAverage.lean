import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Twisted-conjugacy fibers and the finite-action averaging formula behind
`selector_sample.tex`, `cla:allocation-average`. Orbit sizes and fiber
bijections are proved; only actual orbit-representative data are inputs. -/

noncomputable section
namespace Feit.TwistedAllocationAverage

open scoped BigOperators

variable {W Ω K : Type*} [Group W] [MulAction W Ω]
  (τ : MulAut W) (F : Ω → Ω)
  (hF : ∀ w : W, ∀ T : Ω, F (w • T) = τ w • F T)

abbrev Fiber (T : Ω) := {w : W // w • F T = T}

def fiberEquiv (y : W) (T : Ω) : Fiber (W := W) F T ≃ Fiber (W := W) F (y • T) where
  toFun w := ⟨y * w.val * (τ y)⁻¹, by
    rw [hF]
    simpa only [mul_smul, inv_smul_smul] using congrArg (fun z : Ω => y • z) w.property⟩
  invFun w := ⟨y⁻¹ * w.val * τ y, by
    calc
      _ = y⁻¹ • (w.val • F (y • T)) := by simp only [hF, mul_smul]
      _ = T := by rw [w.property]; exact inv_smul_smul y T⟩
  left_inv w := by apply Subtype.ext; simp [mul_assoc]
  right_inv w := by apply Subtype.ext; simp [mul_assoc]

@[simp] theorem fiberEquiv_val (y : W) (T : Ω) (w : Fiber (W := W) F T) :
    (fiberEquiv τ F hF y T w).val = y * w.val * (τ y)⁻¹ := rfl

def stabilizerEquivFiber (T : Ω) (hT : F T = T) :
    MulAction.stabilizer W T ≃ Fiber (W := W) F T where
  toFun v := ⟨v.val, by rw [hT]; exact v.property⟩
  invFun w := ⟨w.val, by simpa only [MulAction.mem_stabilizer_iff, hT] using w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype W] [Fintype Ω] [Field K] [CharZero K]

local instance (T : Ω) : Fintype (Fiber (W := W) F T) := Fintype.ofFinite _
local instance (T : Ω) : Fintype (MulAction.stabilizer W T) := Fintype.ofFinite _
local instance (T : Ω) : Fintype (MulAction.orbit W T) := Fintype.ofFinite _

def fiberSum (f : W → Ω → K) (T : Ω) : K := ∑ w : Fiber (W := W) F T, f w.val T

variable (f : W → Ω → K)
  (hf : ∀ (y w : W) (T : Ω), w • F T = T →
    f (y⁻¹ * w * τ y) (y⁻¹ • T) = f w T)

include hF hf in
omit [Fintype Ω] [CharZero K] in
theorem fiberSum_smul (y : W) (T : Ω) : fiberSum F f (y • T) = fiberSum F f T := by
  classical
  unfold fiberSum
  rw [← (fiberEquiv τ F hF y T).sum_comp (fun w : Fiber (W := W) F (y • T) => f w.val (y • T))]
  apply Finset.sum_congr rfl
  intro w _
  have hh := hf y (fiberEquiv τ F hF y T w).val (y • T)
    (fiberEquiv τ F hF y T w).property
  simpa only [fiberEquiv_val, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right,
    inv_smul_smul, inv_mul_cancel, mul_one] using hh.symm

omit [Fintype Ω] [CharZero K] in
theorem fiberSum_fixed (T : Ω) (hT : F T = T) :
    fiberSum F f T = ∑ v : MulAction.stabilizer W T, f v.val T := by
  exact ((stabilizerEquivFiber (W := W) F T hT).sum_comp (fun w : Fiber (W := W) F T => f w.val T)).symm

variable {I : Type*} [Fintype I] (c : Ω → I) (r : I → Ω)
  (hc : ∀ y : W, ∀ T : Ω, c (y • T) = c T)
  (hr : ∀ i : I, c (r i) = i)
  (htrans : ∀ T : Ω, ∃ y : W, y • r (c T) = T)

local instance (i : I) : Fintype {T : Ω // c T = i} := Fintype.ofFinite _

def classificationFiberEquivOrbit (i : I) : {T : Ω // c T = i} ≃ MulAction.orbit W (r i) where
  toFun T := ⟨T.val, by
    obtain ⟨y, hy⟩ := htrans T.val
    rw [T.property] at hy
    exact ⟨y, hy⟩⟩
  invFun T := ⟨T.val, by
    obtain ⟨y, hy⟩ := T.property
    rw [← hy, hc, hr]⟩
  left_inv _ := rfl
  right_inv _ := rfl

include hc hr htrans in
omit [Fintype I] in
theorem classification_card_mul_stabilizer (i : I) :
    Fintype.card {T : Ω // c T = i} * Fintype.card (MulAction.stabilizer W (r i)) =
      Fintype.card W := by
  rw [Fintype.card_congr (classificationFiberEquivOrbit c r hc hr htrans i)]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group W (r i)

include hF hf htrans in
omit [Fintype I] [Fintype Ω] [CharZero K] in
theorem fiberSum_eq_representative (T : Ω) : fiberSum F f T = fiberSum F f (r (c T)) := by
  obtain ⟨y, hy⟩ := htrans T
  calc
    _ = fiberSum F f (y • r (c T)) := congrArg (fiberSum F f) hy.symm
    _ = _ := fiberSum_smul τ F hF f hf y (r (c T))

include hF hf hc hr htrans in
/-- The literal stabilizer normalization, with one term for each actual
orbit representative. The classifier assumptions only describe its orbits;
neither their cardinalities nor an averaging identity are supplied. -/
theorem average_eq_stabilizer_sums (hrF : ∀ i : I, F (r i) = r i) :
    (∑ T : Ω, fiberSum F f T) / (Fintype.card W : K) =
      ∑ i : I, (∑ v : MulAction.stabilizer W (r i), f v.val (r i)) /
        (Fintype.card (MulAction.stabilizer W (r i)) : K) := by
  classical
  have hs : (∑ T : Ω, fiberSum F f T) =
      ∑ i : I, (Fintype.card {T : Ω // c T = i} : K) * fiberSum F f (r i) := by
    rw [← (Equiv.sigmaFiberEquiv c).sum_comp (fiberSum F f), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    have hconst (T : {T : Ω // c T = i}) : fiberSum F f T.val = fiberSum F f (r i) := by
      simpa only [T.property] using fiberSum_eq_representative τ F hF f hf c r htrans T.val
    simp only [Equiv.sigmaFiberEquiv_apply, hconst, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [fiberSum_fixed F f (r i) (hrF i)]
  have hcard : (Fintype.card {T : Ω // c T = i} : K) *
      (Fintype.card (MulAction.stabilizer W (r i)) : K) = (Fintype.card W : K) := by
    exact_mod_cast classification_card_mul_stabilizer c r hc hr htrans i
  have hW : (Fintype.card W : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS : (Fintype.card (MulAction.stabilizer W (r i)) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (div_eq_div_iff hW hS).mpr
  rw [← hcard]
  ring

end Feit.TwistedAllocationAverage
