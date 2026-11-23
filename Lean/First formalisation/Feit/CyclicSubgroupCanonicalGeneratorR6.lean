import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Coset.Card

/-! Canonical positive-step generators of actual subgroups of a finite cyclic
group. The step is the ambient order divided by the subgroup order, including
the trivial subgroup. No source automorphism or Steinberg hypothesis. -/

noncomputable section
namespace Feit.CyclicSubgroupCanonicalGeneratorR6
open Subgroup

variable (G : Type*) [CommGroup G] [Finite G] [IsCyclic G]

theorem subgroup_eq_power_kernel (H : Subgroup G) :
    H=(powMonoidHom (Nat.card H) : G →* G).ker := by
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    change x^(Nat.card H)=1
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,hx⟩ : H)))
  · rw [IsCyclic.card_powMonoidHom_ker,Nat.gcd_eq_right (card_subgroup_dvd_card H)]

theorem canonical_step_pos (H : Subgroup G) : 0<Nat.card G/Nat.card H :=
  Nat.div_pos (Nat.le_of_dvd Nat.card_pos (card_subgroup_dvd_card H)) Nat.card_pos

theorem canonical_step_dvd (H : Subgroup G) : Nat.card G/Nat.card H ∣ Nat.card G :=
  Nat.div_dvd_of_dvd (card_subgroup_dvd_card H)

theorem canonical_generator_mem (phi : G) (hphi : orderOf phi=Nat.card G) (H : Subgroup G) :
    phi^(Nat.card G/Nat.card H)∈H := by
  have hk : phi^(Nat.card G/Nat.card H)∈(powMonoidHom (Nat.card H) : G →* G).ker := by
    change (phi^(Nat.card G/Nat.card H))^(Nat.card H)=1
    rw [←pow_mul,Nat.div_mul_cancel (card_subgroup_dvd_card H),←hphi]
    exact pow_orderOf_eq_one phi
  exact (congrArg (fun K : Subgroup G => phi^(Nat.card G/Nat.card H) ∈ K) (subgroup_eq_power_kernel G H)).mpr hk

theorem canonical_generator_order (phi : G) (hphi : orderOf phi=Nat.card G) (H : Subgroup G) :
    orderOf (phi^(Nat.card G/Nat.card H))=Nat.card H := by
  rw [orderOf_pow,hphi,Nat.gcd_eq_right (canonical_step_dvd G H)]
  exact Nat.div_div_self (card_subgroup_dvd_card H) (Nat.ne_of_gt Nat.card_pos)

theorem subgroup_eq_canonical_zpowers (phi : G) (hphi : orderOf phi=Nat.card G) (H : Subgroup G) :
    H=Subgroup.zpowers (phi^(Nat.card G/Nat.card H)) := by
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (canonical_generator_mem G phi hphi H))
  rw [Nat.card_zpowers,canonical_generator_order G phi hphi H]

end Feit.CyclicSubgroupCanonicalGeneratorR6
