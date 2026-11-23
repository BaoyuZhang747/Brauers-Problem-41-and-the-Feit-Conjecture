import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The original cyclic-generator partition in the order-thirty argument.
Elements are grouped by their literal generated subgroup, not an abstract
partition of the same size. The original norm/Galois argument supplies the
constant integral weights and their support; this module derives the
totient divisibility of the total sum. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalGeneratorPartitionR51
open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G]

def originalGeneratorFiberEquiv (H : Subgroup G) :
    {g : G // Subgroup.zpowers g = H} ≃ {h : H // orderOf h = Nat.card H} where
  toFun g := ⟨⟨g.val, g.property.le (Subgroup.mem_zpowers g.val)⟩, by
    rw [← Subgroup.orderOf_coe]
    exact (Nat.card_zpowers g.val).symm.trans (congrArg (fun K : Subgroup G => Nat.card K) g.property)⟩
  invFun h := ⟨h.val.val, by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h.val.property)
    have hc : orderOf (h.val.val : G) = Nat.card H :=
      (Subgroup.orderOf_coe h.val).trans h.property
    rw [Nat.card_zpowers, hc]⟩
  left_inv g := by apply Subtype.ext; rfl
  right_inv h := by apply Subtype.ext; apply Subtype.ext; rfl

theorem original_generator_fiber_card (g : G) :
    Nat.card {x : G // Subgroup.zpowers x = Subgroup.zpowers g} =
      (orderOf g).totient := by
  classical
  rw [Nat.card_congr (originalGeneratorFiberEquiv (Subgroup.zpowers g))]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient dvd_rfl,
    Fintype.card_zpowers]

theorem original_generator_partition_divisibility
    (m : ℕ) (eta : G → ℕ)
    (hconstant : ∀ x y : G, Subgroup.zpowers x = Subgroup.zpowers y → eta x = eta y)
    (hvalues : ∀ x : G, m ∣ eta x)
    (hsupport : ∀ x : G, eta x ≠ 0 → m ∣ orderOf x) :
    m * m.totient ∣ ∑ x : G, eta x := by
  classical
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  rw [← Fintype.sum_fiberwise (fun x : G => Subgroup.zpowers x)]
  apply Finset.dvd_sum
  intro H _
  by_cases hne : Nonempty {x : G // Subgroup.zpowers x = H}
  · obtain ⟨⟨g, hg⟩⟩ := hne
    have hsame (x : {x : G // Subgroup.zpowers x = H}) : eta x.val = eta g :=
      hconstant x.val g (x.property.trans hg.symm)
    simp_rw [hsame]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcard : Fintype.card {x : G // Subgroup.zpowers x = H} =
        (orderOf g).totient := by
      rw [← Nat.card_eq_fintype_card, ← hg]
      exact original_generator_fiber_card g
    rw [hcard, Nat.mul_comm ((orderOf g).totient) (eta g)]
    by_cases hzero : eta g = 0
    · simp only [hzero, zero_mul, dvd_zero]
    · exact mul_dvd_mul (hvalues g) (Nat.totient_dvd_of_dvd (hsupport g hzero))
  · letI : IsEmpty {x : G // Subgroup.zpowers x = H} := not_nonempty_iff.mp hne
    simp

end Feit.E8CubicOriginalGeneratorPartitionR51
