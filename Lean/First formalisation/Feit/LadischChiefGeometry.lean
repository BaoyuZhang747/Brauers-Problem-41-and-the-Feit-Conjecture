import Feit.ReplacementChiefGeometry
import Feit.LadischReplacementInput

/-! # The replacement chief geometry for actual Ladisch data

All centrality and product assumptions of the generic group lemmas are
discharged from the precise replacement record. The remaining perfect and
centerless quotient hypotheses belong to the actual chief section.
-/

noncomputable section
namespace Feit.LadischReplacement.Data
open scoped commutatorElement

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : Data Z₀ η₀ Z η) (L : Subgroup A) [L.Normal]

attribute [local instance] normal_V

abbrev chiefGroup : Subgroup A := L ⊓ D.V
abbrev chiefDerived : Subgroup A := ReplacementChiefGeometry.derived D.V L

omit [L.Normal] in
theorem C_le_chiefGroup (hZL : Z ≤ L) : D.C ≤ D.chiefGroup L :=
  fun _ h => ⟨hZL (D.C_le_Z h), D.C_le_V h⟩

omit [L.Normal] in
theorem V_sup_L (hZL : Z ≤ L) : D.V ⊔ L = ⊤ := by
  apply top_unique
  rw [← D.V_sup_Z]
  exact sup_le_sup_left hZL _

theorem intersection_centralizes_V :
    D.V ⊓ Z ≤ Subgroup.centralizer (D.V : Set A) := by
  intro c hc v hv
  have hcC : c ∈ D.C := D.V_inf_Z ▸ hc
  exact congrArg Subtype.val
    (Subgroup.mem_center_iff.mp (D.central_C ⟨c, hcC⟩) ⟨v, hv⟩)

def chiefQuotientEquiv (hZL : Z ≤ L) :
    (D.chiefGroup L) ⧸ D.C.subgroupOf (D.chiefGroup L) ≃* L ⧸ Z.subgroupOf L :=
  (QuotientGroup.quotientMulEquivOfEq
    (by simp only [ReplacementChiefGeometry.C, D.V_inf_Z])).trans
    (ReplacementChiefGeometry.quotientEquiv D.V Z L hZL D.V_sup_Z)

theorem chief_center_eq (hZL : Z ≤ L)
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    Subgroup.center (D.chiefGroup L) = D.C.subgroupOf (D.chiefGroup L) := by
  simpa only [ReplacementChiefGeometry.C, D.V_inf_Z] using
    ReplacementChiefGeometry.center_eq_kernel D.V Z L hZL D.V_sup_Z
      D.intersection_centralizes_V hcenter

theorem chief_center_map (hZL : Z ≤ L)
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    (Subgroup.center (D.chiefGroup L)).map (D.chiefGroup L).subtype = D.C := by
  rw [D.chief_center_eq L hZL hcenter, Subgroup.subgroupOf_map_subtype,
    inf_eq_left.mpr (D.C_le_chiefGroup L hZL)]

theorem chief_commutator_Z_le : ⁅D.chiefGroup L, Z⁆ ≤ D.C := by
  simpa only [ReplacementChiefGeometry.C, D.V_inf_Z] using
    ReplacementChiefGeometry.commutator_Z_le D.V Z L

theorem chiefDerived_perfect (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    Group.IsPerfect (D.chiefDerived L) :=
  ReplacementChiefGeometry.derived_perfect D.V Z L hZL D.V_sup_Z
    D.intersection_centralizes_V

theorem chiefDerived_sup_C (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    D.chiefDerived L ⊔ D.C = D.chiefGroup L := by
  simpa only [ReplacementChiefGeometry.C, D.V_inf_Z] using
    ReplacementChiefGeometry.derived_sup_C D.V Z L hZL D.V_sup_Z

theorem chief_factor (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    ∀ k : D.chiefGroup L, ∃ n : D.chiefDerived L, ∃ c : D.C, (k : A) = n * c := by
  intro k
  obtain ⟨n, c, he⟩ := ReplacementChiefGeometry.factor D.V Z L hZL D.V_sup_Z k
  exact ⟨n, ⟨c, D.V_inf_Z ▸ c.property⟩, he⟩

theorem chiefDerived_center_eq (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    Subgroup.center (D.chiefDerived L) = D.C.subgroupOf (D.chiefDerived L) := by
  simpa only [ReplacementChiefGeometry.C, D.V_inf_Z] using
    ReplacementChiefGeometry.derived_center_eq D.V Z L hZL D.V_sup_Z
      D.intersection_centralizes_V hcenter

theorem chiefDerived_center_map (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    (Subgroup.center (D.chiefDerived L)).map (D.chiefDerived L).subtype =
      D.chiefDerived L ⊓ D.C := by
  rw [D.chiefDerived_center_eq L hZL hcenter, Subgroup.subgroupOf_map_subtype, inf_comm]

def chiefDerivedQuotientEquiv (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    (D.chiefDerived L) ⧸ Subgroup.center (D.chiefDerived L) ≃* L ⧸ Z.subgroupOf L :=
  ReplacementChiefGeometry.derivedQuotientCenterEquiv D.V Z L hZL D.V_sup_Z
    D.intersection_centralizes_V hcenter

theorem chiefDerived_commutes_Z (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    ⁅D.chiefDerived L, Z⁆ = ⊥ :=
  ReplacementChiefGeometry.derived_commutes_Z D.V Z L hZL D.V_sup_Z
    D.intersection_centralizes_V

theorem Z_centralizes_chiefDerived (hZL : Z ≤ L) [Group.IsPerfect (L ⧸ Z.subgroupOf L)] :
    Z ≤ Subgroup.centralizer (D.chiefDerived L : Set A) := by
  apply Subgroup.le_centralizer_iff.mp
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp (D.chiefDerived_commutes_Z L hZL)

end Feit.LadischReplacement.Data
