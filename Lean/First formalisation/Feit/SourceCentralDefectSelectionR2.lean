import Feit.ActualCentralDefectAssemblyR2
import Feit.CentralDefectOrdinaryCoordinatesR2

/-! Specialize the general actual-block assembly to the already constructed
finite Sylow cover. The original representation and its actual extension
are retained. The embedded normal center is proved ambient central from
the actual faithful operator centralizer theorem. The quotient is the
already proved two-group; no source factorization or selected character
is supplied. Transporting the original block to these normal coordinates
is a separate preceding theorem.
-/

noncomputable section
namespace Feit.SourceCentralDefectSelectionR2
open CentralDefectSylowCoverR2 ActualBrauerProjectionR2
open ActualCentralDefectPublishedInputsR2 ActualPIndexCoveringInputR2
open ActualCentralDefectSelectorSignatureR2 ActualCentralDefectSelectorAssemblyR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

abbrev centerImage : Subgroup (Ambient χ R hχ hfaithful B) :=
  (Subgroup.center (normal χ R hχ hfaithful B)).map (normal χ R hχ hfaithful B).subtype

theorem centerImage_le_normal : centerImage χ R hχ hfaithful B ≤ normal χ R hχ hfaithful B :=
  Subgroup.map_subtype_le _

theorem centerImage_central :
    centerImage χ R hχ hfaithful B ≤ Subgroup.center (Ambient χ R hχ hfaithful B) := by
  apply le_trans ?_ (centralizer_le_center χ R hχ hfaithful B)
  rw [centerImage, ← CentralDefectCentralizerGeometryR2.inf_centralizer_eq_map_center]
  exact inf_le_right

theorem centerImage_subgroupOf :
    (centerImage χ R hχ hfaithful B).subgroupOf (normal χ R hχ hfaithful B) =
      Subgroup.center (normal χ R hχ hfaithful B) :=
  Subgroup.comap_map_eq_self_of_injective (normal χ R hχ hfaithful B).subtype_injective _

/-- Choose the genuine upper block and its actual defect group, then derive
the precise factorization, center intersection and degree-qualified selector
for the same normal character used by the finite matched-pair construction. -/
theorem exists_actual_defect_and_selection
    (C : GlobalBrauerResidueConvention 2)
    (hcover : UniqueCoveringInput 2 C.field)
    (hFactor : FactorizationInput 2 C.field)
    (hNS : ReductionSupportedSelectorStatement 2 C)
    (hSerre : C.SerreLatticeIndependenceInput)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (b : ModularBlocks.Block C.field (normal χ R hχ hfaithful B))
    (hsupport : C.OrdinarySupportedAt F b (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B)))
    (hdefect : IsDefectGroupByProjection 2 b (Subgroup.center (normal χ R hχ hfaithful B))) :
    ∃ (bE : ModularBlocks.Block C.field (Ambient χ R hχ hfaithful B))
      (D : Subgroup (Ambient χ R hχ hfaithful B)),
      IsDefectGroupByProjection 2 bE D ∧
      normal χ R hχ hfaithful B ⊔ D = ⊤ ∧
      normal χ R hχ hfaithful B ⊓ D = centerImage χ R hχ hfaithful B ∧
      ∃! ψ : Irr (lowerNormalizer (normal χ R hχ hfaithful B) D),
        Odd (RestrictionSelectedRationalR2.multiplicity (normal χ R hχ hfaithful B)
          (Subgroup.normalizer (D : Set (Ambient χ R hχ hfaithful B)))
          (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B)) ψ) ∧
        twoDegreeType (normal χ R hχ hfaithful B) (centerImage χ R hχ hfaithful B) D ψ.degree := by
  have hd : IsDefectGroupByProjection 2 b
      ((centerImage χ R hχ hfaithful B).subgroupOf (normal χ R hχ hfaithful B)) := by
    rw [centerImage_subgroupOf]
    exact hdefect
  obtain ⟨bE, D, h51, hfactor, hinter, hselection⟩ :=
    ActualCentralDefectAssemblyR2.exists_factorization_and_selection
      (normal χ R hχ hfaithful B) (centerImage χ R hχ hfaithful B)
      C hcover hFactor hNS hSerre F
      (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B))
      (Irr.ofOrdinary (ambientOrdinary χ R hχ hfaithful B))
      (ambientOrdinary_normal χ R hχ hfaithful B) b hsupport
      (centerImage_le_normal χ R hχ hfaithful B) (centerImage_central χ R hχ hfaithful B)
      (quotient_isTwoGroup χ R hχ hfaithful B) hd
  exact ⟨bE, D, h51.2.2.2.2.2.2.2, hfactor, hinter, hselection⟩

end Feit.SourceCentralDefectSelectionR2
