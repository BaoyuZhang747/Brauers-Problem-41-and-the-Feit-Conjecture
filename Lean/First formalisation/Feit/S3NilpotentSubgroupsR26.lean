import Feit.S3ParityR11
import Mathlib.GroupTheory.Nilpotent

/-! The actual nilpotent outer-subgroup exhaustion used in `fin:u6-two`.
This proves the permutation-group clauses only; it supplies no identification
of the original unitary group's outer automorphism group or character table. -/
noncomputable section
namespace Feit.S3NilpotentSubgroupsR26

private theorem center_eq_bot :
    Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  change g = 1
  have h : ∀ g : Equiv.Perm (Fin 3),
      (∀ p : Equiv.Perm (Fin 3), p * g = g * p) → g = 1 := by decide
  exact h g (Subgroup.mem_center_iff.mp hg)

private theorem subgroup_card_options (H : Subgroup (Equiv.Perm (Fin 3))) :
    Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
  have he := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (S3ParityR11.even_card_dvd_three H)
  have hq := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp
    (S3ParityR11.quotient_card_dvd_two H)
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (S3ParityR11.evenSubgroup H)
  rcases he with he | he <;> rcases hq with hq | hq <;>
    rw [he, hq] at hc <;> omega

theorem nilpotent_card (H : Subgroup (Equiv.Perm (Fin 3)))
    [Group.IsNilpotent H] :
    Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
  have hnot : Nat.card H ≠ 6 := by
    intro h6
    have hS : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      norm_num [Nat.card_eq_fintype_card, Fintype.card_perm]
      decide
    have htop : H = ⊤ := H.eq_top_of_card_eq (h6.trans hS.symm)
    have ht : Group.IsNilpotent (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
      rw [← htop]
      infer_instance
    letI : Group.IsNilpotent (Equiv.Perm (Fin 3)) := Group.isNilpotent_top.mp ht
    exact Group.IsNilpotent.center_ne_bot (Equiv.Perm (Fin 3)) center_eq_bot
  rcases subgroup_card_options H with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot h)

theorem nilpotent_subgroup_classification (H : Subgroup (Equiv.Perm (Fin 3)))
    [Group.IsNilpotent H] :
    H = ⊥ ∨ (Nat.card H = 2 ∧ IsCyclic H) ∨ (Nat.card H = 3 ∧ IsCyclic H) := by
  rcases nilpotent_card H with h | h | h
  · exact Or.inl (Subgroup.card_eq_one.mp h)
  · exact Or.inr (Or.inl ⟨h, isCyclic_of_prime_card h⟩)
  · exact Or.inr (Or.inr ⟨h, isCyclic_of_prime_card h⟩)

private theorem involutions_conjugate :
    ∀ a b : Equiv.Perm (Fin 3), a ≠ 1 → a ^ 2 = 1 → b ≠ 1 → b ^ 2 = 1 →
      ∃ g : Equiv.Perm (Fin 3), MulAut.conj g a = b := by decide

theorem order_two_subgroups_conjugate (H K : Subgroup (Equiv.Perm (Fin 3)))
    (hH : Nat.card H = 2) (hK : Nat.card K = 2) :
    ∃ g : Equiv.Perm (Fin 3), H.map (MulAut.conj g).toMonoidHom = K := by
  have hcycH : IsCyclic H := isCyclic_of_prime_card hH
  have hcycK : IsCyclic K := isCyclic_of_prime_card hK
  obtain ⟨a, ha⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp hcycH
  obtain ⟨b, hb⟩ := K.isCyclic_iff_exists_zpowers_eq_top.mp hcycK
  have hoa : orderOf a = 2 := by rw [← Nat.card_zpowers, ha, hH]
  have hob : orderOf b = 2 := by rw [← Nat.card_zpowers, hb, hK]
  have ha1 : a ≠ 1 := by intro h; subst a; simp at hoa
  have hb1 : b ≠ 1 := by intro h; subst b; simp at hob
  have ha2 : a ^ 2 = 1 := by rw [← hoa]; exact pow_orderOf_eq_one a
  have hb2 : b ^ 2 = 1 := by rw [← hob]; exact pow_orderOf_eq_one b
  obtain ⟨g, hg⟩ := involutions_conjugate a b ha1 ha2 hb1 hb2
  refine ⟨g, ?_⟩
  rw [← ha, MonoidHom.map_zpowers]
  change Subgroup.zpowers ((MulAut.conj g) a) = K
  rw [hg, hb]

end Feit.S3NilpotentSubgroupsR26
