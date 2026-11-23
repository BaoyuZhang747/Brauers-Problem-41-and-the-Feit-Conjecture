import Feit.ModularBlockQuotientInflationR2
import Feit.ActualBrauerProjectionR2

/-! General published central p-quotient block input and its literal algebraic
consequences. Navarro (1998), Theorems 9.9(b) and 9.10, printed pages 199--201,
give the block bijection and defect quotients. The natural quotient-algebra
map is the one in the setup on printed page 198. The precise reference scope
is recorded in central-p-quotient-block-resume2-reference-review.json.

The input is universal over all finite groups and central p-subgroups over
an algebraically closed characteristic-p field. Defect groups are the actual
maximal nonzero Brauer-projection subgroups. No inhabitant of this published
proposition is provided. None of its fields or quantifiers refers to an
original manuscript character, a rationality assertion or a matched pair.
-/

noncomputable section
namespace Feit.CentralPQuotientBlockInputR2
open ModularBlocks ModularBlocks.QuotientInflationR2 ActualBrauerProjectionR2
universe u

/-- The central specialization of the general published quotient theorem.
Both the block map and the defect preimages use the literal quotient map. -/
def CentralPQuotientInput (p : ℕ) (K : Type u) [Field K] [IsAlgClosed K]
    [CharP K p] [Fact p.Prime] : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (Z : Subgroup G) [Z.Normal],
    Z ≤ Subgroup.center G → IsPGroup p Z →
    ∃ e : Block K G ≃ Block K (G ⧸ Z),
      (∀ b, quotientAlgebraMap Z b.val = (e b).val) ∧
      (∀ (b : Block K G) (Dbar : Subgroup (G ⧸ Z)),
        IsDefectGroupByProjection p (e b) Dbar ↔
          IsDefectGroupByProjection p b (Dbar.comap (QuotientGroup.mk' Z)))

variable {p : ℕ} {K G : Type u} [Field K] [IsAlgClosed K] [CharP K p] [Fact p.Prime]
  [Group G] [Finite G]
  (hinput : CentralPQuotientInput p K) (Z : Subgroup G) [Z.Normal]
  (hcentral : Z ≤ Subgroup.center G) (hp : IsPGroup p Z)

/-- Select the equivalence from an explicitly supplied general published input. -/
def blockEquiv : Block K G ≃ Block K (G ⧸ Z) :=
  (hinput G Z hcentral hp).choose

theorem blockEquiv_map (b : Block K G) :
    quotientAlgebraMap Z b.val = (blockEquiv hinput Z hcentral hp b).val :=
  (hinput G Z hcentral hp).choose_spec.1 b

theorem defect_preimage_iff (b : Block K G) (Dbar : Subgroup (G ⧸ Z)) :
    IsDefectGroupByProjection p (blockEquiv hinput Z hcentral hp b) Dbar ↔
      IsDefectGroupByProjection p b (Dbar.comap (QuotientGroup.mk' Z)) :=
  (hinput G Z hcentral hp).choose_spec.2 b Dbar

/-- Equality under the actual quotient-algebra map determines the upper block. -/
theorem map_eq_iff (b : Block K G) (B : Block K (G ⧸ Z)) :
    quotientAlgebraMap Z b.val = B.val ↔ blockEquiv hinput Z hcentral hp b = B := by
  rw [blockEquiv_map hinput Z hcentral hp]
  exact ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩

def liftBlock (B : Block K (G ⧸ Z)) : Block K G :=
  (blockEquiv hinput Z hcentral hp).symm B

theorem liftBlock_map (B : Block K (G ⧸ Z)) :
    quotientAlgebraMap Z (liftBlock hinput Z hcentral hp B).val = B.val := by
  rw [blockEquiv_map hinput Z hcentral hp]
  exact congrArg Subtype.val ((blockEquiv hinput Z hcentral hp).apply_symm_apply B)

theorem liftBlock_unique (B : Block K (G ⧸ Z)) (b : Block K G)
    (hb : quotientAlgebraMap Z b.val = B.val) : b = liftBlock hinput Z hcentral hp B := by
  apply (blockEquiv hinput Z hcentral hp).injective
  exact ((map_eq_iff hinput Z hcentral hp b B).mp hb).trans
    ((blockEquiv hinput Z hcentral hp).apply_symm_apply B).symm

theorem liftBlock_defect_preimage_iff (B : Block K (G ⧸ Z)) (Dbar : Subgroup (G ⧸ Z)) :
    IsDefectGroupByProjection p B Dbar ↔
      IsDefectGroupByProjection p (liftBlock hinput Z hcentral hp B)
        (Dbar.comap (QuotientGroup.mk' Z)) := by
  simpa only [liftBlock, Equiv.apply_symm_apply] using
    defect_preimage_iff hinput Z hcentral hp (liftBlock hinput Z hcentral hp B) Dbar

theorem defect_map_iff (b : Block K G) (D : Subgroup G) (hZD : Z ≤ D) :
    IsDefectGroupByProjection p (blockEquiv hinput Z hcentral hp b)
      (D.map (QuotientGroup.mk' Z)) ↔ IsDefectGroupByProjection p b D := by
  have hk : (QuotientGroup.mk' Z).ker ≤ D := by
    simpa only [QuotientGroup.ker_mk'] using hZD
  simpa only [Subgroup.comap_map_eq_self hk] using
    defect_preimage_iff hinput Z hcentral hp b (D.map (QuotientGroup.mk' Z))

/-- The preimage of the trivial quotient defect group is exactly Z. -/
theorem liftBlock_defect_of_trivial (B : Block K (G ⧸ Z))
    (hB : IsDefectGroupByProjection p B ⊥) :
    IsDefectGroupByProjection p (liftBlock hinput Z hcentral hp B) Z := by
  have hd := (liftBlock_defect_preimage_iff hinput Z hcentral hp B ⊥).mp hB
  change IsDefectGroupByProjection p (liftBlock hinput Z hcentral hp B)
    (QuotientGroup.mk' Z).ker at hd
  simpa only [QuotientGroup.ker_mk'] using hd

/-- This compatibility is proved from the actual map/action theorem; it is
not a separate assertion in the published block-correspondence input. -/
theorem supports_liftBlock_iff {V : Type u} [AddCommGroup V] [Module K V]
    (B : Block K (G ⧸ Z)) (ρ : Representation K (G ⧸ Z) V) :
    Supports (liftBlock hinput Z hcentral hp B) (quotientInflation Z ρ) ↔ Supports B ρ :=
  supports_quotientInflation_iff Z _ B (liftBlock_map hinput Z hcentral hp B) ρ

include hinput hcentral hp in
/-- General lifting of a genuine trivial-defect quotient block, with no
designated ordinary character or source-specific block hypothesis. -/
theorem exists_unique_lift_of_trivial_defect (B : Block K (G ⧸ Z))
    (hB : IsDefectGroupByProjection p B ⊥) :
    ∃! b : Block K G, quotientAlgebraMap Z b.val = B.val ∧ IsDefectGroupByProjection p b Z := by
  refine ⟨liftBlock hinput Z hcentral hp B,
    ⟨liftBlock_map hinput Z hcentral hp B, liftBlock_defect_of_trivial hinput Z hcentral hp B hB⟩, ?_⟩
  intro b hb
  exact liftBlock_unique hinput Z hcentral hp B b hb.1

end Feit.CentralPQuotientBlockInputR2
