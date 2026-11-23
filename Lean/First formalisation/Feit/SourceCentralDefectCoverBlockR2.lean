import Feit.CentralDefectOrdinaryCoordinatesR2
import Feit.FixedGlobalOrdinaryBlockSupportR2
import Feit.ActualBrauerProjectionGroupEquivR2

/-! Transport the same actual block and finite coefficient system to the
embedded normal copy in the constructed Sylow cover. Support is transported
by the actual group-algebra equivalence, and the maximal projection-defect
predicate is transported by the same group isomorphism. The normal character
is identified with the original character through that isomorphism.
-/

noncomputable section
namespace Feit.SourceCentralDefectCoverBlockR2
open CentralDefectSylowCoverR2 ModularBlocks ActualBrauerProjectionR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

theorem normal_character_pullback :
    Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B) =
      VirtualFiberProduct.pullbackIrr (normalEquiv χ R hχ hfaithful B).symm χ := by
  apply Irr.ext
  intro n
  obtain ⟨t, rfl⟩ := (normalEquiv χ R hχ hfaithful B).surjective n
  change (normalOrdinary χ R hχ hfaithful B).character
    (normalEquiv χ R hχ hfaithful B t) = _
  rw [normalOrdinary_equiv, VirtualFiberProduct.pullbackIrr_apply,
    MulEquiv.symm_apply_apply]

variable (C : GlobalBrauerResidueConvention 2)

def normalBlock (b : Block C.field T) : Block C.field (normal χ R hχ hfaithful B) :=
  blockGroupEquiv (normalEquiv χ R hχ hfaithful B) b

theorem normal_block_supported
    (hSerre : C.SerreLatticeIndependenceInput)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (b : Block C.field T) (hb : C.OrdinarySupportedAt F b χ) :
    C.OrdinarySupportedAt F (normalBlock χ R hχ hfaithful B C b)
      (Irr.ofOrdinary (normalOrdinary χ R hχ hfaithful B)) := by
  rw [normal_character_pullback]
  exact (C.ordinarySupportedAt_groupEquiv_iff F hSerre
    (normalEquiv χ R hχ hfaithful B) b χ).mpr hb

theorem normal_block_defect (b : Block C.field T)
    (hb : IsDefectGroupByProjection 2 b (Subgroup.center T)) :
    IsDefectGroupByProjection 2 (normalBlock χ R hχ hfaithful B C b)
      (Subgroup.center (normal χ R hχ hfaithful B)) := by
  exact (isDefectGroup_center_groupEquiv_iff
    (normalEquiv χ R hχ hfaithful B) b).mpr hb

end Feit.SourceCentralDefectCoverBlockR2
