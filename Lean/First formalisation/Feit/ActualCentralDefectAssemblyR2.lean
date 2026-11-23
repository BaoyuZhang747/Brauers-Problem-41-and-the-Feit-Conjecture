import Feit.FixedGlobalBlockUniquenessR2
import Feit.ActualPIndexCoveringInputR2
import Feit.ActualCentralDefectSelectorAssemblyR2

/-! General assembly from an actual supported lower character with central
defect and its same actual ambient extension. Lower-block invariance is
proved, the unique covering block is obtained from the reviewed universal
p-index theorem, and its defect group is chosen by finite maximality.
The reviewed general NS inputs then give factorization and the precise
degree-qualified odd restriction selector. No factorization, selection or
lower invariance is an assumption of the final theorem.

The original-source block transfer and the finite-cover coordinate transport
are separate stages; this file does not claim the full manuscript result.
-/

noncomputable section
namespace Feit.ActualCentralDefectAssemblyR2
open ModularBlocks ActualBrauerProjectionR2 ActualCentralDefectPublishedInputsR2
open ActualCentralDefectSelectorSignatureR2 ActualCentralDefectSelectorAssemblyR2
open ActualPIndexCoveringInputR2

variable {p : ℕ} [Fact p.Prime] (C : GlobalBrauerResidueConvention p)
  {E : Type} [Group E] [Finite E] (N Z : Subgroup E) [N.Normal]

/-- The original extension supplies block invariance through its literal
ordinary trace; actual upper block and defect data are then constructed. -/
theorem exists_actual_hypothesis51
    (hcover : UniqueCoveringInput p C.field) (hSerre : C.SerreLatticeIndependenceInput)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (θ : Irr N) (X : Irr E) (hX : ∀ n : N, X n.val = θ n)
    (b : Block C.field N) (hsupport : C.OrdinarySupportedAt F b θ)
    (hZN : Z ≤ N) (hcentral : Z ≤ Subgroup.center E) (hindex : IsPGroup p (E ⧸ N))
    (hdefect : IsDefectGroupByProjection p b (Z.subgroupOf N)) :
    ∃ (B : Block C.field E) (D : Subgroup E), Hypothesis51 p N Z b B D :=
  ActualPIndexCoveringInputR2.exists_hypothesis51 N Z b hcover hZN hcentral hindex
    (C.block_invariant_of_extension F N hSerre b θ X hX hsupport) hdefect

/-- General published inputs yield actual factorization and degree-qualified
selection after all their block prerequisites have been derived. -/
theorem exists_factorization_and_selection
    (C : GlobalBrauerResidueConvention 2)
    (hcover : UniqueCoveringInput 2 C.field)
    (hFactor : FactorizationInput 2 C.field)
    (hNS : ReductionSupportedSelectorStatement 2 C)
    (hSerre : C.SerreLatticeIndependenceInput)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (θ : Irr N) (X : Irr E) (hX : ∀ n : N, X n.val = θ n)
    (b : Block C.field N) (hsupport : C.OrdinarySupportedAt F b θ)
    (hZN : Z ≤ N) (hcentral : Z ≤ Subgroup.center E) (hindex : IsPGroup 2 (E ⧸ N))
    (hdefect : IsDefectGroupByProjection 2 b (Z.subgroupOf N)) :
    ∃ (B : Block C.field E) (D : Subgroup E),
      Hypothesis51 2 N Z b B D ∧ N ⊔ D = ⊤ ∧ N ⊓ D = Z ∧
      ∃! ψ : Irr (lowerNormalizer N D),
        Odd (RestrictionSelectedRationalR2.multiplicity N (Subgroup.normalizer (D : Set E)) θ ψ) ∧
        twoDegreeType N Z D ψ.degree := by
  obtain ⟨B, D, h51⟩ := exists_actual_hypothesis51 C N Z hcover hSerre F θ X hX b hsupport
    hZN hcentral hindex hdefect
  exact ⟨B, D, h51, factorization_and_selection N Z D C hFactor hNS F b B h51 θ X hX hsupport⟩

end Feit.ActualCentralDefectAssemblyR2
