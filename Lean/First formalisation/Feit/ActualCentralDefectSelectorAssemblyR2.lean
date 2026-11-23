import Feit.ActualCentralDefectSelectorSignatureR2
import Feit.RestrictionSelectedRationalR2

/-!
# The degree-qualified published selector in actual multiplicity coordinates

The restriction pairing in the general published signature equals the actual
natural-number intertwiner multiplicity. At p=2 its positive prime-to-p
condition is exactly odd multiplicity. The actual relative-degree qualifier
is retained in both directions. The prescribed ambient extension supplies
the D-invariance needed by the general input; no lower-character rationality
or normalizer invariance is supplied as a premise.

Use of the general selector and factorization inputs is explicitly conditional.
This module does not construct the source block or its covering/defect data.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.ActualCentralDefectSelectorAssemblyR2
open ActualCentralDefectPublishedInputsR2 ActualCentralDefectSelectorSignatureR2

variable {E : Type} [Group E] [Finite E] (N Z D : Subgroup E)

/-- The source's actual maximal relative degree type, without dropping its
qualifier when the multiplicity is odd. -/
def twoDegreeType (n : ℕ) : Prop :=
  ordProj[2] n = ordProj[2] (Z.subgroupOf (lowerNormalizer N D)).index

theorem restrictionSelector_two_iff (θ : Irr N) (ψ : Irr (lowerNormalizer N D)) :
    RestrictionSelector 2 N Z D θ ψ ↔
      Odd (RestrictionSelectedRationalR2.multiplicity N (Subgroup.normalizer (D : Set E)) θ ψ) ∧
      twoDegreeType N Z D ψ.degree := by
  have hp := RestrictionSelectedRationalR2.multiplicity_pairing
    N (Subgroup.normalizer (D : Set E)) θ ψ
  change characterInnerProduct (ψ : lowerNormalizer N D → ℂ)
    (fun x => θ (Subgroup.inclusion inf_le_left x)) =
      (RestrictionSelectedRationalR2.multiplicity N (Subgroup.normalizer (D : Set E)) θ ψ : ℂ) at hp
  constructor
  · rintro ⟨hd, m, hm, hnot, hpair⟩
    have he : RestrictionSelectedRationalR2.multiplicity
        N (Subgroup.normalizer (D : Set E)) θ ψ = m :=
      Nat.cast_injective (hp.symm.trans hpair)
    refine ⟨?_, hd⟩
    rw [he]
    exact Nat.not_even_iff_odd.mp (fun h => hnot h.two_dvd)
  · rintro ⟨ho, hd⟩
    refine ⟨hd, RestrictionSelectedRationalR2.multiplicity
      N (Subgroup.normalizer (D : Set E)) θ ψ, ?_, ho.not_two_dvd_nat, hp⟩
    obtain ⟨k, hk⟩ := ho
    omega

/-- Existence and uniqueness translate with the same degree qualifier. -/
theorem unique_restrictionSelector_two_iff (θ : Irr N) :
    (∃! ψ : Irr (lowerNormalizer N D), RestrictionSelector 2 N Z D θ ψ) ↔
    ∃! ψ : Irr (lowerNormalizer N D),
      Odd (RestrictionSelectedRationalR2.multiplicity N (Subgroup.normalizer (D : Set E)) θ ψ) ∧
      twoDegreeType N Z D ψ.degree := by
  constructor
  · rintro ⟨ψ, hψ, hu⟩
    refine ⟨ψ, (restrictionSelector_two_iff N Z D θ ψ).mp hψ, ?_⟩
    intro η hη
    exact hu η ((restrictionSelector_two_iff N Z D θ η).mpr hη)
  · rintro ⟨ψ, hψ, hu⟩
    refine ⟨ψ, (restrictionSelector_two_iff N Z D θ ψ).mpr hψ, ?_⟩
    intro η hη
    exact hu η ((restrictionSelector_two_iff N Z D θ η).mp hη)

variable [N.Normal]

/-- The same original extension gives D-invariance, and the reviewed general
selector input then yields the precise odd-multiplicity/degree condition
consumed by the independent rationality and normalizer-invariance proofs. -/
theorem selection_of_published_input (C : GlobalBrauerResidueConvention 2)
    (hNS : ReductionSupportedSelectorStatement 2 C)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (b : ModularBlocks.Block C.field N) (B : ModularBlocks.Block C.field E)
    (h51 : Hypothesis51 2 N Z b B D)
    (θ : Irr N) (X : Irr E) (hX : ∀ n : N, X n.val = θ n)
    (hsupport : C.OrdinarySupportedAt F b θ) :
    ∃! ψ : Irr (lowerNormalizer N D),
      Odd (RestrictionSelectedRationalR2.multiplicity N (Subgroup.normalizer (D : Set E)) θ ψ) ∧
      twoDegreeType N Z D ψ.degree := by
  apply (unique_restrictionSelector_two_iff N Z D θ).mp
  exact hNS E N Z b B D F θ h51 hsupport
    (RestrictionSelectionDomainR2.invariant_of_extension N D θ X hX)

/-- Rationality and normalizer invariance are derived for that same selected
character from the actual extension and actual unique degree-qualified
multiplicity, not included in the published block input. -/
theorem selected_rational_invariant_of_published_input
    (C : GlobalBrauerResidueConvention 2)
    (hNS : ReductionSupportedSelectorStatement 2 C)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (b : ModularBlocks.Block C.field N) (B : ModularBlocks.Block C.field E)
    (h51 : Hypothesis51 2 N Z b B D)
    (θ : Irr N) (X : Irr E) (hX : ∀ n : N, X n.val = θ n)
    (hsupport : C.OrdinarySupportedAt F b θ) (hrational : θ.field = ⊥)
    (hM : BrauerRealisationInput (lowerNormalizer N D)) :
    ∃! ψ : Irr (lowerNormalizer N D),
      (Odd (RestrictionSelectedRationalR2.multiplicity N (Subgroup.normalizer (D : Set E)) θ ψ) ∧
        twoDegreeType N Z D ψ.degree) ∧
      ψ.field = ⊥ ∧ ∀ h : Subgroup.normalizer (D : Set E), ∀ m : lowerNormalizer N D,
        ψ (CoprimeMultiplicitySourceGeometryR2.intersectionAction
          N (Subgroup.normalizer (D : Set E)) h m) = ψ m :=
  RestrictionSelectedRationalR2.exists_unique_selected_of_extension
    N (Subgroup.normalizer (D : Set E)) θ X hX hrational hM (twoDegreeType N Z D)
      (selection_of_published_input N Z D C hNS F b B h51 θ X hX hsupport)

/-- General factorization and actual degree-qualified selection, with the
published hypotheses still visible. No central-defect source block is
constructed by this conditional assembly helper. -/
theorem factorization_and_selection (C : GlobalBrauerResidueConvention 2)
    (hFactor : FactorizationInput 2 C.field)
    (hNS : ReductionSupportedSelectorStatement 2 C)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (b : ModularBlocks.Block C.field N) (B : ModularBlocks.Block C.field E)
    (h51 : Hypothesis51 2 N Z b B D)
    (θ : Irr N) (X : Irr E) (hX : ∀ n : N, X n.val = θ n)
    (hsupport : C.OrdinarySupportedAt F b θ) :
    N ⊔ D = ⊤ ∧ N ⊓ D = Z ∧
    ∃! ψ : Irr (lowerNormalizer N D),
      Odd (RestrictionSelectedRationalR2.multiplicity N (Subgroup.normalizer (D : Set E)) θ ψ) ∧
      twoDegreeType N Z D ψ.degree := by
  exact ⟨(hFactor E N Z b B D h51).1, (hFactor E N Z b B D h51).2,
    selection_of_published_input N Z D C hNS F b B h51 θ X hX hsupport⟩

end Feit.ActualCentralDefectSelectorAssemblyR2
