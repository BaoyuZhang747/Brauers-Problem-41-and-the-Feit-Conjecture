import Feit.TwistedAllocationAverage
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exact averaging over a fixed subgroup of an automorphism

The two geometric hypotheses are literal assertions about twisted conjugation:
every twisted class meets the fixed subgroup, and a twisted conjugator between
fixed elements is fixed.  The fiber cardinality and both normalization factors
are proved here.  No character value or averaging identity is an input.
-/

noncomputable section
open scoped BigOperators Classical

namespace Feit.TwistedCentralizerAverageR3

variable {G : Type*} [Group G] (σ : MulAut G)

abbrev fixed : Subgroup G := MonoidHom.eqLocus σ.toMonoidHom (MonoidHom.id G)

def twist (a v : G) : G := σ a * v * a⁻¹

@[simp] theorem fixed_apply (v : fixed σ) : σ v.val = v.val := v.property

theorem twist_mul (a b v : G) : twist σ (a * b) v = twist σ a (twist σ b v) := by
  simp only [twist, map_mul, mul_inv_rev]
  group

variable (hsep : ∀ (a : G) (v w : fixed σ), twist σ a v.val = w.val → σ a = a)

/-- Every nonempty fiber is an actual torsor for the fixed subgroup. -/
def fiberEquiv (a : G) (v : fixed σ) :
    fixed σ ≃ {q : G × fixed σ // twist σ q.1 q.2.val = twist σ a v.val} where
  toFun c := ⟨(a * c.val, c⁻¹ * v * c), by
    simp only [twist, map_mul, fixed_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_rev]
    group⟩
  invFun q := ⟨a⁻¹ * q.val.1, by
    apply hsep _ q.val.2 v
    calc
      twist σ (a⁻¹ * q.val.1) q.val.2.val =
          (σ a)⁻¹ * twist σ q.val.1 q.val.2.val * a := by
            simp only [twist, map_mul, map_inv, mul_inv_rev, inv_inv]
            group
      _ = (σ a)⁻¹ * twist σ a v.val * a := by rw [q.property]
      _ = v.val := by simp [twist, mul_assoc]⟩
  left_inv c := by apply Subtype.ext; simp
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · apply Subtype.ext
      change (a⁻¹ * q.val.1)⁻¹ * v.val * (a⁻¹ * q.val.1) = q.val.2.val
      have hc : σ (a⁻¹ * q.val.1) = a⁻¹ * q.val.1 := by
        apply hsep _ q.val.2 v
        calc
          twist σ (a⁻¹ * q.val.1) q.val.2.val =
              (σ a)⁻¹ * twist σ q.val.1 q.val.2.val * a := by
                simp only [twist, map_mul, map_inv, mul_inv_rev, inv_inv]
                group
          _ = (σ a)⁻¹ * twist σ a v.val * a := by rw [q.property]
          _ = v.val := by simp [twist, mul_assoc]
      have he : twist σ (a⁻¹ * q.val.1) q.val.2.val = v.val := by
        calc
          _ = (σ a)⁻¹ * twist σ q.val.1 q.val.2.val * a := by
            simp only [twist, map_mul, map_inv, mul_inv_rev, inv_inv]
            group
          _ = (σ a)⁻¹ * twist σ a v.val * a := by rw [q.property]
          _ = v.val := by simp [twist, mul_assoc]
      rw [twist, hc] at he
      have hh := congrArg (fun x : G => (a⁻¹ * q.val.1)⁻¹ * x * (a⁻¹ * q.val.1)) he
      calc
        _ = (a⁻¹ * q.val.1)⁻¹ *
            (a⁻¹ * q.val.1 * q.val.2.val * (a⁻¹ * q.val.1)⁻¹) * (a⁻¹ * q.val.1) := hh.symm
        _ = q.val.2.val := by group

variable [Fintype G]
local instance : Fintype (fixed σ) := Fintype.ofFinite _

include hsep

omit [Fintype G] in
theorem card_fiber (hsurj : ∀ u : G, ∃ (a : G) (v : fixed σ), twist σ a v.val = u)
    (u : G) :
    Nat.card {q : G × fixed σ // twist σ q.1 q.2.val = u} = Nat.card (fixed σ) := by
  obtain ⟨a, v, rfl⟩ := hsurj u
  exact Nat.card_congr (fiberEquiv σ hsep a v).symm

variable {K : Type*} [Field K] [CharZero K]

/-- Exact normalized reduction, valid for every twisted-class function. -/
theorem average (hsurj : ∀ u : G, ∃ (a : G) (v : fixed σ), twist σ a v.val = u)
    (f : G → K) (hf : ∀ (a : G) (v : fixed σ), f (twist σ a v.val) = f v.val) :
    (Nat.card G : K)⁻¹ * ∑ u : G, f u =
      (Nat.card (fixed σ) : K)⁻¹ * ∑ v : fixed σ, f v.val := by
  let t : G × fixed σ → G := fun q => twist σ q.1 q.2.val
  let (u : G) : Fintype {q : G × fixed σ // t q = u} := Fintype.ofFinite _
  have hcount : ∑ q : G × fixed σ, f (t q) =
      (Nat.card (fixed σ) : K) * ∑ u : G, f u := by
    rw [← (Equiv.sigmaFiberEquiv t).sum_comp (fun q => f (t q)), Fintype.sum_sigma]
    simp only [Equiv.sigmaFiberEquiv_apply]
    have hh (u : G) : ∑ q : {q : G × fixed σ // t q = u}, f (t q.val) =
        (Nat.card (fixed σ) : K) * f u := by
      simp only [show ∀ q : {q : G × fixed σ // t q = u}, t q.val = u from
        fun q => q.property, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, card_fiber σ hsep hsurj u]
    simp only [hh, ← Finset.mul_sum]
  have hother : ∑ q : G × fixed σ, f (t q) =
      (Nat.card G : K) * ∑ v : fixed σ, f v.val := by
    simp only [Fintype.sum_prod_type, t, hf, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hg : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : (Nat.card (fixed σ) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he := hcount.symm.trans hother
  field_simp
  linear_combination he

end Feit.TwistedCentralizerAverageR3
