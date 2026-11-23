import Feit.LadischChiefGeometry
import Feit.BKNTPrimitiveInputs
import Feit.LadischCommonConstituent

/-!
# The actual BKNT normalizer in the replacement group

The commutator bound proves that Z normalizes the subgroup returned by
BKNT. Its normalizer is proper by the proved self-normalizing intersection
argument. The common constituent on the embedded center of K is transported
to the actual subgroup C, so that the normalizer character lies above eta.
No new field-return or primitive-reduction conclusion is assumed here.
-/

noncomputable section
namespace Feit

open scoped commutatorElement

/-- The actual commutator inclusion supplies normalization of every
intermediate subgroup containing C. -/
theorem le_normalizer_of_commutator_le
    {A : Type*} [Group A] (K Z C U : Subgroup A)
    (hUK : U ≤ K) (hCU : C ≤ U) (hcomm : ⁅K, Z⁆ ≤ C) :
    Z ≤ Subgroup.normalizer (U : Set A) := by
  apply Subgroup.le_normalizer_iff_commutator_le_left.mpr
  exact ((Subgroup.commutator_mono hUK le_rfl).trans hcomm).trans hCU

/-- Transport the literal common constituent across an equality of actual
embedded subgroups, retaining both actual restriction inclusions. -/
theorem BKNT.Theorem43Reduction.common_on_equal_subgroup
    {A : Type} [Group A] [Finite A] {K : Subgroup A} {Ξ : Irr A}
    (R : BKNT.Theorem43Reduction K Ξ) (C : Subgroup A)
    (hC : BKNT.ambientCenter K = C)
    (hCN : C ≤ Subgroup.normalizer (R.subgroup : Set A)) :
    ∃ δ : Irr C, Irr.LiesAbove C.subtype δ Ξ ∧
      Irr.LiesAbove (Subgroup.inclusion hCN) δ R.character := by
  subst C
  exact R.common

namespace LadischReplacement.Data

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}
  (D : Data Z₀ η₀ Z η) (L : Subgroup A) [L.Normal]

/-- The generic normalization criterion with the replacement commutator
bound discharged. Neither perfectness nor centerlessness is needed here. -/
theorem Z_le_normalizer_of_chief_intermediate (U : Subgroup A)
    (hUK : U ≤ D.chiefGroup L) (hCU : D.C ≤ U) :
    Z ≤ Subgroup.normalizer (U : Set A) :=
  le_normalizer_of_commutator_le (D.chiefGroup L) Z D.C U hUK hCU
    (D.chief_commutator_Z_le L)

/-- BKNT's embedded center is the literal cyclic subgroup of the replacement. -/
theorem bknt_ambientCenter_eq (hZL : Z ≤ L)
    (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥) :
    BKNT.ambientCenter (D.chiefGroup L) = D.C :=
  D.chief_center_map L hZL hcenter

variable (hZL : Z ≤ L) (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥)
  {Ξ : Irr A} (R : BKNT.Theorem43Reduction (D.chiefGroup L) Ξ)

include hZL hcenter

theorem bknt_C_le_subgroup : D.C ≤ R.subgroup := by
  rw [← D.bknt_ambientCenter_eq L hZL hcenter]
  exact R.center_le

theorem bknt_normalizer_contains_Z : Z ≤ Subgroup.normalizer (R.subgroup : Set A) :=
  D.Z_le_normalizer_of_chief_intermediate L R.subgroup R.subgroup_lt.le
    (D.bknt_C_le_subgroup L hZL hcenter R)

/-- Both properties needed by the return to the original group are derived
from the actual BKNT subgroup and the replacement geometry. -/
theorem bknt_normalizer_geometry :
    Z ≤ Subgroup.normalizer (R.subgroup : Set A) ∧
      Subgroup.normalizer (R.subgroup : Set A) ≠ ⊤ :=
  ⟨D.bknt_normalizer_contains_Z L hZL hcenter R, R.normalizer_proper⟩

/-- The published common-center constituent is exactly a common C
constituent after the proved equality of actual embedded subgroups. -/
theorem bknt_common_on_C :
    ∃ δ : Irr D.C, Irr.LiesAbove D.C.subtype δ Ξ ∧
      Irr.LiesAbove (Subgroup.inclusion
        (D.C_le_Z.trans (D.bknt_normalizer_contains_Z L hZL hcenter R))) δ R.character := by
  exact R.common_on_equal_subgroup D.C (D.bknt_ambientCenter_eq L hZL hcenter)
    (D.C_le_Z.trans (D.bknt_normalizer_contains_Z L hZL hcenter R))

/-- The actual character on the proper normalizer lies above eta, as
required by the preserved Ladisch correspondence. -/
theorem bknt_character_liesAbove_eta
    (hΞ : Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) Ξ) :
    Irr.LiesAbove (Subgroup.inclusion (D.bknt_normalizer_contains_Z L hZL hcenter R))
      (Irr.ofOrdinary η) R.character :=
  D.common_constituent_liesAbove_eta Ξ hΞ (Subgroup.normalizer (R.subgroup : Set A))
    (D.bknt_normalizer_contains_Z L hZL hcenter R) R.character
    (D.bknt_common_on_C L hZL hcenter R)

end LadischReplacement.Data
end Feit
