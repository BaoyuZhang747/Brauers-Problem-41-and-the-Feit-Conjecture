import Feit.ComplementNormalConjugatorR4
import Mathlib.GroupTheory.OrderOfElement

/-!
# An actual coprime power component in a cyclic complement coset

The power is constructed from coprimeness. Its cyclic subgroup is proved to
be a complement and its quotient image is the given generator. No Jordan
decomposition or element-conjugacy theorem is an input.
-/

noncomputable section
namespace Feit.CyclicComplementPowerR4

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
  (z : G) (hcomp : N.IsComplement' (Subgroup.zpowers z))

theorem cyclic_card (x : G) : Nat.card (Subgroup.zpowers x) = orderOf x := by
  classical
  letI := Fintype.ofFinite G
  exact Nat.card_eq_fintype_card.trans Fintype.card_zpowers

include hcomp in
theorem quotient_order : orderOf (QuotientGroup.mk' N z) = orderOf z := by
  let f := (QuotientGroup.mk' N).comp (Subgroup.zpowers z).subtype
  have hf : Function.Injective f :=
    (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcomp.symm).1
  exact (orderOf_injective f hf (⟨z, Subgroup.mem_zpowers z⟩ : Subgroup.zpowers z)).trans
    (orderOf_injective (Subgroup.zpowers z).subtype Subtype.coe_injective _).symm

theorem coset_power_mem (u : N) : (z * u.val) ^ orderOf z ∈ N := by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' N ((z * u.val) ^ orderOf z) = 1
  rw [map_pow, map_mul, show QuotientGroup.mk' N u.val = 1 from
    (QuotientGroup.eq_one_iff _).mpr u.property, mul_one]
  rw [← map_pow, pow_orderOf_eq_one, map_one]

include hcomp in
/-- A commuting power of z*u has precisely the order and quotient image of z. -/
theorem exists_power_complement (hcop : (Nat.card N).Coprime (orderOf z)) (u : N) :
    ∃ b : G, Commute b (z * u.val) ∧
      QuotientGroup.mk' N b = QuotientGroup.mk' N z ∧
      orderOf b = orderOf z ∧ N.IsComplement' (Subgroup.zpowers b) := by
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := z) hcop
  let b := ((z * u.val) ^ Nat.card N) ^ k
  have hq : QuotientGroup.mk' N b = QuotientGroup.mk' N z := by
    simp only [b, map_pow, map_mul, show QuotientGroup.mk' N u.val = 1 from
      (QuotientGroup.eq_one_iff _).mpr u.property, mul_one]
    rw [← map_pow, ← map_pow, hk]
  have hp : b ^ orderOf z = 1 := by
    have hn : ((z * u.val) ^ orderOf z) ^ Nat.card N = 1 := by
      exact congrArg N.subtype
        (pow_card_eq_one' (x := (⟨_, coset_power_mem N z u⟩ : N)))
    calc
      b ^ orderOf z = (((z * u.val) ^ orderOf z) ^ Nat.card N) ^ k := by
        simp only [b, ← pow_mul]
        congr 1
        ac_rfl
      _ = 1 := by rw [hn, one_pow]
  have ho : orderOf b = orderOf z := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one hp) (by
      have hd := orderOf_map_dvd (QuotientGroup.mk' N) b
      rwa [hq, quotient_order N z hcomp] at hd)
  refine ⟨b, ?_, hq, ho, ?_⟩
  · exact ((Commute.refl (z * u.val)).pow_left (Nat.card N)).pow_left k
  · apply Subgroup.isComplement'_of_coprime
    · simpa only [cyclic_card, ho] using hcomp.card_mul_card
    · simpa only [cyclic_card, ho] using hcop

end Feit.CyclicComplementPowerR4
