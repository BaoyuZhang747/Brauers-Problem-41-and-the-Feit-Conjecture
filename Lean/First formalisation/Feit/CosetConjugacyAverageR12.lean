import Feit.TwistedAllocationAverage
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Mathlib.SetTheory.Cardinal.Finite

/-! Literal conjugacy classes inside one coset of a normal subgroup.
The weighted orbit formula and its centralizer denominators are derived
from actual orbit-stabilizer cardinalities. -/

noncomputable section
open scoped BigOperators Classical

namespace Feit.CosetConjugacyAverageR12

section FiniteAction
variable {H Ω K : Type*} [Group H] [Fintype H] [Fintype Ω]
  [MulAction H Ω] [Field K] [CharZero K]

local instance : Fintype (MulAction.orbitRel.Quotient H Ω) := Fintype.ofFinite _
local instance (x : Ω) : Fintype (MulAction.stabilizer H x) := Fintype.ofFinite _

theorem weighted_orbit_sum (f : Ω → K) (hf : ∀ (h : H) (x : Ω), f (h • x) = f x) :
    (∑ x : Ω, f x) / (Nat.card H : K) =
      ∑ q : MulAction.orbitRel.Quotient H Ω,
        f q.out / (Nat.card (MulAction.stabilizer H q.out) : K) := by
  let c : Ω → MulAction.orbitRel.Quotient H Ω := Quotient.mk''
  let r : MulAction.orbitRel.Quotient H Ω → Ω := Quotient.out
  have hc : ∀ h x, c (h • x) = c x := fun _ _ =>
    MulAction.orbitRel.Quotient.quotient_smul_eq
  have hr : ∀ q, c (r q) = q := Quotient.out_eq'
  have ht : ∀ x : Ω, ∃ h : H, h • r (c x) = x := by
    intro x
    exact Quotient.exact (hr (c x)).symm
  letI (q : MulAction.orbitRel.Quotient H Ω) : Fintype {x : Ω // c x = q} :=
    Fintype.ofFinite _
  have hconst (x : Ω) : f x = f (r (c x)) := by
    obtain ⟨h, hh⟩ := ht x
    exact (congrArg f hh).symm.trans (hf h (r (c x)))
  have hs : (∑ x : Ω, f x) =
      ∑ q, (Fintype.card {x : Ω // c x = q} : K) * f (r q) := by
    rw [← (Equiv.sigmaFiberEquiv c).sum_comp f, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro q _
    have hh (x : {x : Ω // c x = q}) : f x.val = f (r q) := by
      simpa only [x.property] using hconst x.val
    simp only [Equiv.sigmaFiberEquiv_apply, hh, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  have hcard : (Fintype.card {x : Ω // c x = q} : K) *
      (Nat.card (MulAction.stabilizer H (r q)) : K) = (Nat.card H : K) := by
    simpa only [Nat.card_eq_fintype_card, Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : K))
        (TwistedAllocationAverage.classification_card_mul_stabilizer c r hc hr ht q)
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := MulAction.stabilizer H (r q))).ne')).mpr
  change ((Fintype.card {x : Ω // c x = q} : K) * f (r q)) *
    (Nat.card (MulAction.stabilizer H (r q)) : K) = f (r q) * (Nat.card H : K)
  rw [← hcard]
  ring
end FiniteAction

variable {A : Type*} [Group A] (N : Subgroup A) (g : A)

def Coset := {x : A // x * g⁻¹ ∈ N}

def cosetEquiv : N ≃ Coset N g where
  toFun n := ⟨n.val * g, by simpa only [mul_inv_cancel_right] using n.property⟩
  invFun x := ⟨x.val * g⁻¹, x.property⟩
  left_inv n := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

instance [Finite N] : Finite (Coset N g) := Finite.of_equiv N (cosetEquiv N g)

instance [N.Normal] : MulAction N (Coset N g) where
  smul n x := ⟨n.val * x.val * n.val⁻¹, by
    have hn : g * n.val⁻¹ * g⁻¹ ∈ N :=
      Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem n.property) g
    convert N.mul_mem (N.mul_mem n.property x.property) hn using 1 <;> group⟩
  one_smul x := by
    apply Subtype.ext
    change (1 : A) * x.val * (1 : A)⁻¹ = x.val
    simp
  mul_smul a b x := by
    apply Subtype.ext
    change (a.val * b.val) * x.val * (a.val * b.val)⁻¹ =
      a.val * (b.val * x.val * b.val⁻¹) * a.val⁻¹
    group

@[simp] theorem smul_val [N.Normal] (n : N) (x : Coset N g) :
    (n • x).val = n.val * x.val * n.val⁻¹ := rfl

def centralizer (x : A) : Subgroup N :=
  (Subgroup.centralizer ({x} : Set A)).comap N.subtype

theorem stabilizer_eq_centralizer [N.Normal] (x : Coset N g) :
    MulAction.stabilizer N x = centralizer N x.val := by
  ext n
  rw [MulAction.mem_stabilizer_iff]
  change (n • x = x) ↔ n.val ∈ Subgroup.centralizer ({x.val} : Set A)
  constructor
  · intro h
    have hv : n.val * x.val * n.val⁻¹ = x.val :=
      congrArg (fun z : Coset N g => z.val) h
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (mul_inv_eq_iff_eq_mul.mp hv)
  · intro h
    apply Subtype.ext
    change n.val * x.val * n.val⁻¹ = x.val
    exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_singleton_iff.mp h)

theorem centralizer_card_pos [Finite N] (x : A) : 0 < Nat.card (centralizer N x) :=
  Nat.card_pos

section Average
variable [Fintype N] [N.Normal]
local instance : Fintype (Coset N g) := Fintype.ofFinite _
local instance : Fintype (MulAction.orbitRel.Quotient N (Coset N g)) := Fintype.ofFinite _

theorem class_average {K : Type*} [Field K] [CharZero K]
    (f : A → K) (hf : ∀ n : N, ∀ x : A, f (n.val * x * n.val⁻¹) = f x) :
    (Nat.card N : K)⁻¹ * ∑ n : N, f (n.val * g) =
      ∑ q : MulAction.orbitRel.Quotient N (Coset N g),
        f q.out.val / (Nat.card (centralizer N q.out.val) : K) := by
  have h := weighted_orbit_sum (H := N) (Ω := Coset N g)
    (fun x => f x.val) (fun n x => hf n x.val)
  have hs : (∑ x : Coset N g, f x.val) = ∑ n : N, f (n.val * g) :=
    ((cosetEquiv N g).sum_comp (fun x : Coset N g => f x.val)).symm
  rw [hs] at h
  simpa only [stabilizer_eq_centralizer, div_eq_mul_inv, mul_comm] using h
end Average

end Feit.CosetConjugacyAverageR12
