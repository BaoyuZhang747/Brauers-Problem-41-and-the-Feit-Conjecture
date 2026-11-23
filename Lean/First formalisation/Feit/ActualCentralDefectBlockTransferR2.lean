import Feit.OrdinaryDefectZeroBlockInputR2
import Feit.FixedGlobalBlockSupportTransportR2
import Feit.CentralPQuotientBlockInputR2
import Feit.FiniteCyclotomicPairR2

/-! A general derived central-defect block transfer. The quotient character
has degree defect zero and its inflation agrees with the original character
on prime-regular elements. Genuine block support transfers through the actual
quotient algebra map and actual reductions. The coefficient field and both
models are constructed from the existing general Brauer realization inputs.

Only the reviewed general defect-zero and central-quotient block statements,
and the existing stable-reduction inputs, are supplied. No central-defect
block, ordinary block membership, rationality or source-specific conclusion
is assumed. This does not yet construct a covering block in a larger group.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ActualCentralDefectBlockTransferR2
open ModularBlocks ActualBrauerProjectionR2 CentralPQuotientBlockInputR2
open NavarroSpathLinearRelativeDefectInputR2

variable {p : ℕ} [Fact p.Prime] (C : GlobalBrauerResidueConvention p)
  {G : Type} [Group G] [Finite G] (Z : Subgroup G) [Z.Normal]

/-- With actual common models, both support transfers are derived from their
literal traces and group-algebra maps. -/
theorem exists_block_of_models
    (hzero : C.DefectZeroBlockInput) (hquot : CentralPQuotientInput p C.field)
    (hSerre : C.SerreLatticeIndependenceInput) (htrace : C.NavarroStableTraceInput G)
    (hcentral : Z ≤ Subgroup.center G) (hp : IsPGroup p Z)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ F]
    (hcard : Nat.card G ∣ m) (χ : Irr G) (κ : Irr (G ⧸ Z))
    {d e : ℕ} (ρ : Representation F G (Fin d → F))
    (τ : Representation F (G ⧸ Z) (Fin e → F))
    (hρ : ∀ g, (ρ.character g : ℂ) = χ g)
    (hτ : ∀ q, (τ.character q : ℂ) = κ q)
    (hκ : DefectZero p κ)
    (hregular : ∀ g, IsPrimeRegular p g → χ g = κ (QuotientGroup.mk' Z g)) :
    ∃ b : Block C.field G,
      C.ModelSupported F b ρ ∧ C.OrdinarySupportedAt F b χ ∧
      IsDefectGroupByProjection p b Z := by
  obtain ⟨B, hB, hBD⟩ := hzero F (G ⧸ Z) κ e τ hτ hκ
  let b := liftBlock hquot Z hcentral hp B
  have hinflate : C.ModelSupported F b (τ.comp (QuotientGroup.mk' Z)) :=
    (C.modelSupported_comp_iff F hSerre (QuotientGroup.mk' Z) b B
      (liftBlock_map hquot Z hcentral hp B) τ).mpr hB
  have hmodel : C.ModelSupported F b ρ :=
    (C.modelSupported_iff_of_regular_character_eq F htrace hcard b
      ρ (τ.comp (QuotientGroup.mk' Z)) (fun g hg =>
        (hρ g).trans ((hregular g hg).trans (hτ (QuotientGroup.mk' Z g)).symm))).mpr hinflate
  exact ⟨b, hmodel, ⟨d, ρ, hρ, hmodel⟩,
    liftBlock_defect_of_trivial hquot Z hcentral hp B hBD⟩

/-- The common field and models are constructed, rather than assumed. The
block is a genuine primitive central idempotent supporting the original χ. -/
theorem exists_central_defect_block
    (hzero : C.DefectZeroBlockInput) (hquot : CentralPQuotientInput p C.field)
    (hSerre : C.SerreLatticeIndependenceInput) (htrace : C.NavarroStableTraceInput G)
    (hcentral : Z ≤ Subgroup.center G) (hp : IsPGroup p Z)
    (χ : Irr G) (κ : Irr (G ⧸ Z))
    (hG : BrauerRealisationInput G) (hQ : BrauerRealisationInput (G ⧸ Z))
    (hκ : DefectZero p κ)
    (hregular : ∀ g, IsPrimeRegular p g → χ g = κ (QuotientGroup.mk' Z g)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (b : Block C.field G),
      F ≤ cyclotomicClosure ∧ C.OrdinarySupportedAt F b χ ∧
      IsDefectGroupByProjection p b Z := by
  let D := FiniteCyclotomicPairR2.build χ.realization κ.realization hG hQ
  let : NeZero D.index := ⟨D.index_pos.ne'⟩
  obtain ⟨b, _, hs, hd⟩ := exists_block_of_models C Z hzero hquot hSerre htrace
    hcentral hp D.field D.upper_card_dvd χ κ D.upper D.lower
    (FiniteCyclotomicPairR2.build_upper_affords χ κ hG hQ)
    (FiniteCyclotomicPairR2.build_lower_affords χ κ hG hQ) hκ hregular
  exact ⟨D.field, inferInstance, b, D.field_le_closure, hs, hd⟩

end Feit.ActualCentralDefectBlockTransferR2
