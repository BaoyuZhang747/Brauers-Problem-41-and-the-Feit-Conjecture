import Feit.SourceCentralDefectQuotientCharacterR2
import Feit.ActualCentralDefectBlockTransferR2

/-! The first paragraph of `fin:central-two-defect`, with the original rho.
The central linear constituent and quotient character are derived, as are the
common finite coefficient field and genuine reduction support. The block is
an actual primitive central idempotent, with defect given by the actual
maximal nonzero Brauer-projection predicate.

The general published NS5.6, Navarro defect-zero and central-quotient block
inputs remain explicit, together with the reviewed realization and reduction
inputs. No source-specific block, support or defect conclusion is a premise.
This packet does not construct a covering block, a lower character or a
matched pair; those belong to later paragraphs of the source proposition.
-/

noncomputable section
namespace Feit.SourceCentralDefectBlockR2

open NavarroSpathLinearRelativeDefectInputR2
open ModularBlocks ActualBrauerProjectionR2 CentralPQuotientBlockInputR2

variable {G : Type} [Group G] [Finite G]
  (ρ : OrdinaryIrreducibleCharacter G) (C : GlobalBrauerResidueConvention 2)

/-- Both the quotient witness and the genuine block of the original rho are
constructed from the source degree condition and the general published inputs.
Perfectness, simplicity of the quotient and rationality are unnecessary for
this bounded first-paragraph conclusion. -/
theorem exists_quotient_and_central_defect_block
    (hNS : LinearRelativeDefectZeroInput.{0})
    (hzero : C.DefectZeroBlockInput) (hquot : CentralPQuotientInput 2 C.field)
    (hSerre : C.SerreLatticeIndependenceInput) (htrace : C.NavarroStableTraceInput G)
    (hG : BrauerRealisationInput G)
    (hQ : BrauerRealisationInput (G ⧸ Subgroup.center G))
    (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2)
    (hdegree : NavarroSpathLinearRelativeDefectInputR2.primePart 2 ρ.degree =
      NavarroSpathLinearRelativeDefectInputR2.primePart 2 (Subgroup.center G).index) :
    ∃ κ : Irr (G ⧸ Subgroup.center G), DefectZero 2 κ ∧
      (∀ g : G, IsPrimeRegular 2 g →
        κ (QuotientGroup.mk' (Subgroup.center G) g) = ρ.character g) ∧
      ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (b : Block C.field G),
        F ≤ cyclotomicClosure ∧ C.OrdinarySupportedAt F b (Irr.ofOrdinary ρ) ∧
        IsDefectGroupByProjection 2 b (Subgroup.center G) := by
  obtain ⟨κ, hκ, hregular⟩ :=
    SourceCentralDefectQuotientCharacterR2.exists_quotient_character
      ρ hNS hfaithful hZ hdegree
  have hp : IsPGroup 2 (Subgroup.center G) :=
    IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hZ)
  refine ⟨κ, hκ, hregular, ?_⟩
  exact ActualCentralDefectBlockTransferR2.exists_central_defect_block
    C (Subgroup.center G) hzero hquot hSerre htrace le_rfl hp
    (Irr.ofOrdinary ρ) κ hG hQ hκ (fun g hg => (hregular g hg).symm)

/-- The original character lies in a genuine central-defect block, over one
constructed finite coefficient field and the prescribed global convention. -/
theorem exists_central_defect_block
    (hNS : LinearRelativeDefectZeroInput.{0})
    (hzero : C.DefectZeroBlockInput) (hquot : CentralPQuotientInput 2 C.field)
    (hSerre : C.SerreLatticeIndependenceInput) (htrace : C.NavarroStableTraceInput G)
    (hG : BrauerRealisationInput G)
    (hQ : BrauerRealisationInput (G ⧸ Subgroup.center G))
    (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.center G) = 2)
    (hdegree : NavarroSpathLinearRelativeDefectInputR2.primePart 2 ρ.degree =
      NavarroSpathLinearRelativeDefectInputR2.primePart 2 (Subgroup.center G).index) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (b : Block C.field G),
      F ≤ cyclotomicClosure ∧ C.OrdinarySupportedAt F b (Irr.ofOrdinary ρ) ∧
      IsDefectGroupByProjection 2 b (Subgroup.center G) := by
  obtain ⟨_, _, _, hblock⟩ := exists_quotient_and_central_defect_block
    ρ C hNS hzero hquot hSerre htrace hG hQ hfaithful hZ hdegree
  exact hblock

end Feit.SourceCentralDefectBlockR2
