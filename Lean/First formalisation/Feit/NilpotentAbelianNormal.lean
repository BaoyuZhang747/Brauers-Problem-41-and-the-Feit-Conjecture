import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A nilpotent group detected by its abelian normal subgroups

If every abelian normal subgroup is central, the second upper central term
is central: an element of that term generates, together with the center,
an abelian normal subgroup. The upper central series then stays inside the
center, and nilpotence forces the whole group to be abelian.
-/

noncomputable section
namespace Feit

open Subgroup

variable {G : Type*} [Group G]

/-- The inverse image of a central cyclic subgroup modulo the center is
an actual abelian normal subgroup of the original group. -/
theorem central_cyclic_preimage
    (x : G) (hx : x ∈ Subgroup.upperCentralSeriesStep (center G)) :
    let H := (zpowers (QuotientGroup.mk' (center G) x)).comap
      (QuotientGroup.mk' (center G))
    H.Normal ∧ IsMulCommutative H ∧ x ∈ H := by
  let q := QuotientGroup.mk' (center G)
  let K := zpowers (q x)
  let H := K.comap q
  have hxq : q x ∈ center (G ⧸ center G) := by
    simpa only [Subgroup.upperCentralSeriesStep_eq_comap_center, mem_comap] using hx
  have hK : K ≤ center (G ⧸ center G) := zpowers_le.mpr hxq
  let : K.Normal := {
    conj_mem := fun k hk g => by
      have hc := Subgroup.mem_center_iff.mp (hK hk) g
      simpa only [hc, mul_assoc, mul_inv_cancel, mul_one] using hk }
  have hH : H.Normal := inferInstance
  let f : H →* K := (q.comp H.subtype).codRestrict K (fun y => y.property)
  have hf : f.ker ≤ center H := by
    intro y hy
    have hyq : q (y : G) = 1 := congrArg (fun k : K => (k : G ⧸ center G)) hy
    have hyc : (y : G) ∈ center G := (QuotientGroup.eq_one_iff (y : G)).mp hyq
    apply Subgroup.mem_center_iff.mpr
    intro z
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hyc z
  exact ⟨hH, f.isMulCommutative_of_isCyclic_of_ker_le_center hf, mem_zpowers (q x)⟩

/-- A nilpotent group whose abelian normal subgroups are all central is
abelian. No finiteness hypothesis or character-theoretic input is needed. -/
theorem isMulCommutative_of_nilpotent_abelian_normal_central
    [Group.IsNilpotent G]
    (h : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H ≤ center G) :
    IsMulCommutative G := by
  have hstep : Subgroup.upperCentralSeriesStep (center G) ≤ center G := by
    intro x hx
    obtain ⟨hN, hC, hxH⟩ := central_cyclic_preimage x hx
    exact h _ hN hC hxH
  have hseries : ∀ n, Subgroup.upperCentralSeries G n ≤ center G := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      apply hstep
      exact fun y => ih (Subgroup.mem_upperCentralSeries_succ_iff.mp hx y)
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent G
  apply center_eq_top_iff.mp
  apply top_unique
  rw [← hn]
  exact hseries n

end Feit
