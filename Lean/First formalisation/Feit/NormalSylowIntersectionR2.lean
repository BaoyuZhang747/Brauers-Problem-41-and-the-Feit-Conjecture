import Feit.SylowSupplementR2
import Mathlib.GroupTheory.IsPerfect

/-! Actual Sylow intersection with a normal subgroup. The finite index
calculation constructs the Sylow subgroup on the literal intersection;
perfectness gives the properness used in `twice_odd_degree.tex39–40`. -/

noncomputable section
namespace Feit.NormalSylowIntersectionR2

variable {E : Type*} [Group E] [Finite E]
  (N : Subgroup E) [N.Normal]

/-- For a normal N, the index of H intersect N in N divides the index of H. -/
theorem intersection_index_dvd (H : Subgroup E) : (H.subgroupOf N).index ∣ H.index := by
  let I := H.map (QuotientGroup.mk' N)
  have hc : N.relIndex H = Nat.card I := by
    simpa only [QuotientGroup.ker_mk'] using
      (Subgroup.relIndex_ker H (QuotientGroup.mk' N))
  have hcard : Nat.card I * I.index = N.index := I.card_mul_index
  have hfirst := Subgroup.relIndex_mul_index (show H ⊓ N ≤ N from inf_le_right)
  rw [Subgroup.inf_relIndex_right] at hfirst
  have hsecond := Subgroup.relIndex_mul_index (show H ⊓ N ≤ H from inf_le_left)
  rw [Subgroup.inf_relIndex_left, hc] at hsecond
  have heq : Nat.card I * ((H.subgroupOf N).index * I.index) = Nat.card I * H.index := by
    calc
      _ = H.relIndex N * (Nat.card I * I.index) := by
        change Nat.card I * (H.relIndex N * I.index) = _
        ac_rfl
      _ = H.relIndex N * N.index := by rw [hcard]
      _ = _ := hfirst.trans hsecond.symm
  exact ⟨I.index, (Nat.eq_of_mul_eq_mul_left Nat.card_pos heq).symm⟩

variable {p : ℕ} [Fact p.Prime]

/-- The Sylow subgroup is constructed on Q subgroupOf N, without replacing
the actual intersection by a conjugate. -/
def sylow (Q : Sylow p E) : Sylow p N :=
  (Q.isPGroup'.comap_of_injective N.subtype Subtype.val_injective).toSylow
    (fun h => Q.not_dvd_index (h.trans (intersection_index_dvd N (Q : Subgroup E))))

@[simp] theorem sylow_coe (Q : Sylow p E) :
    (sylow N Q : Subgroup N) = (Q : Subgroup E).subgroupOf N := rfl

@[simp] theorem sylow_map (Q : Sylow p E) :
    (sylow N Q : Subgroup N).map N.subtype = (Q : Subgroup E) ⊓ N := by
  exact Subgroup.subgroupOf_map_subtype _ _

omit [N.Normal] in
/-- A nontrivial finite perfect group cannot itself be a p-group. -/
theorem intersection_proper [Group.IsPerfect N] [Nontrivial N] (Q : Sylow p E) :
    N ⊓ (Q : Subgroup E) < N := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  have hle : N ≤ (Q : Subgroup E) := heq ▸ inf_le_right
  exact Group.IsPerfect.not_isNilpotent N (Q.isPGroup'.to_le hle).isNilpotent

end Feit.NormalSylowIntersectionR2
