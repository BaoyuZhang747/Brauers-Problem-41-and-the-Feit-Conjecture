import Feit.PerfectCentralDefect

/-!
# Central commutators and perfect subgroups

These group lemmas supply the commutation and centralizer arguments in
round08 `red:components` and after `red:perfect-chief`. Centralizers, subgroup
images, and quotient maps all refer to the actual ambient group.
-/

namespace Feit

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- If the commutators with a perfect subgroup centralize that subgroup, they
are trivial. Only one of the two subgroups needs to be perfect. -/
theorem commutator_eq_bot_of_perfect_of_le_centralizer
    (H K : Subgroup G) [Group.IsPerfect H]
    (hcomm : ⁅H, K⁆ ≤ Subgroup.centralizer H) : ⁅H, K⁆ = ⊥ := by
  have h1 : ⁅⁅H, K⁆, H⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hcomm
  have h2 : ⁅⁅K, H⁆, H⁆ = ⊥ := by
    rw [Subgroup.commutator_comm K H]
    exact h1
  have h3 : ⁅⁅H, H⁆, K⁆ = ⊥ :=
    Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
  simpa only [Subgroup.commutator_eq_self] using h3

/-- In particular, perfect subgroups whose mutual commutators are central
commute. This proves the group assertion used for the components. -/
theorem commutator_eq_bot_of_perfect_of_le_center
    (H K : Subgroup G) [Group.IsPerfect H]
    (hcomm : ⁅H, K⁆ ≤ Subgroup.center G) : ⁅H, K⁆ = ⊥ :=
  commutator_eq_bot_of_perfect_of_le_centralizer H K
    (hcomm.trans (Subgroup.center_le_centralizer (G := G) (H : Set G)))

theorem le_centralizer_of_perfect_of_commutator_le_center
    (H K : Subgroup G) [Group.IsPerfect H]
    (hcomm : ⁅H, K⁆ ≤ Subgroup.center G) : H ≤ Subgroup.centralizer K :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (commutator_eq_bot_of_perfect_of_le_center H K hcomm)

/-- Conjugation by an element of the actual normalizer, as a homomorphism of
the subgroup. -/
def subgroupConjugation (N : Subgroup G) (g : G)
    (hg : g ∈ Subgroup.normalizer N) : N →* N :=
  (N.normalizerMonoidHom ⟨g, hg⟩).toMonoidHom

@[simp] theorem subgroupConjugation_apply_coe
    (N : Subgroup G) (g : G) (hg : g ∈ Subgroup.normalizer N) (n : N) :
    (subgroupConjugation N g hg n : G) = g * n * g⁻¹ := rfl

/-- The central-defect theorem applied to actual ambient conjugation: an
element with central defect on a perfect subgroup belongs to its centralizer. -/
theorem mem_centralizer_of_perfect_central_defect
    (N : Subgroup G) [Group.IsPerfect N] (g : G) (hg : g ∈ Subgroup.normalizer N)
    (hdefect : ∀ n : N,
      n⁻¹ * subgroupConjugation N g hg n ∈ Subgroup.center N) :
    g ∈ Subgroup.centralizer N := by
  intro n hn
  have heq := congrArg Subtype.val
    (perfect_hom_eq_self_of_central_defect (subgroupConjugation N g hg)
      hdefect ⟨n, hn⟩)
  change g * n * g⁻¹ = n at heq
  exact (mul_inv_eq_iff_eq_mul.mp heq).symm

/-- The image of a subgroup's center in the ambient group centralizes the
subgroup. This keeps the distinction between `Z(N)` and `Z(G)` explicit. -/
theorem map_center_subtype_le_centralizer (N : Subgroup G) :
    (Subgroup.center N).map N.subtype ≤ Subgroup.centralizer N := by
  rintro x ⟨z, hz, rfl⟩ y hy
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩)

/-- Quotienting by a kernel that centralizes a perfect subgroup introduces no
new elements into its centralizer. The assertion is stronger than the central
kernel case and does not need normality of the perfect subgroup. -/
theorem centralizer_quotient_comap_eq_of_perfect
    (N C : Subgroup G) [Group.IsPerfect N] [C.Normal]
    (hC : C ≤ Subgroup.centralizer N) :
    (Subgroup.centralizer (N.map (QuotientGroup.mk' C))).comap
      (QuotientGroup.mk' C) = Subgroup.centralizer N := by
  let P : Subgroup G :=
    (Subgroup.centralizer (N.map (QuotientGroup.mk' C))).comap (QuotientGroup.mk' C)
  have hcomm : ⁅N, P⁆ ≤ C := by
    apply Subgroup.commutator_le.mpr
    intro n hn p hp
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' C ⁅n, p⁆ = 1
    rw [map_commutatorElement]
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    exact hp (QuotientGroup.mk' C n) ⟨n, hn, rfl⟩
  have hzero : ⁅N, P⁆ = ⊥ :=
    commutator_eq_bot_of_perfect_of_le_centralizer N P (hcomm.trans hC)
  apply le_antisymm
  · exact Subgroup.le_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hzero)
  · intro p hp q hq
    obtain ⟨n, hn, rfl⟩ := hq
    change QuotientGroup.mk' C n * QuotientGroup.mk' C p =
      QuotientGroup.mk' C p * QuotientGroup.mk' C n
    rw [← map_mul, ← map_mul, hp n hn]

/-- Source-shaped specialization: the quotient kernel lies in the center of
the perfect normal subgroup, with `Z(N)` embedded in the original group. -/
theorem centralizer_quotient_comap_eq_of_kernel_le_center
    (N C : Subgroup G) [N.Normal] [Group.IsPerfect N] [C.Normal]
    (hC : C ≤ (Subgroup.center N).map N.subtype) :
    (Subgroup.centralizer (N.map (QuotientGroup.mk' C))).comap
      (QuotientGroup.mk' C) = Subgroup.centralizer N :=
  centralizer_quotient_comap_eq_of_perfect N C
    (hC.trans (map_center_subtype_le_centralizer N))

/-- The corresponding equality inside the quotient group: its centralizer
is exactly the image of the original centralizer. -/
theorem centralizer_quotient_eq_map_of_perfect
    (N C : Subgroup G) [Group.IsPerfect N] [C.Normal]
    (hC : C ≤ Subgroup.centralizer N) :
    Subgroup.centralizer (N.map (QuotientGroup.mk' C)) =
      (Subgroup.centralizer N).map (QuotientGroup.mk' C) := by
  rw [← centralizer_quotient_comap_eq_of_perfect N C hC,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C)]

theorem centralizer_quotient_eq_map_of_kernel_le_center
    (N C : Subgroup G) [N.Normal] [Group.IsPerfect N] [C.Normal]
    (hC : C ≤ (Subgroup.center N).map N.subtype) :
    Subgroup.centralizer (N.map (QuotientGroup.mk' C)) =
      (Subgroup.centralizer N).map (QuotientGroup.mk' C) :=
  centralizer_quotient_eq_map_of_perfect N C
    (hC.trans (map_center_subtype_le_centralizer N))

end Feit
