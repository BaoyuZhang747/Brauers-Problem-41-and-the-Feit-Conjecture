import Feit.SourceCentralDefectBlockR2
import Feit.SourceCentralDefectCoverBlockR2
import Feit.SourceCentralDefectSelectionR2
import Feit.CentralDefectCoprimeAssemblyR2
import Feit.SourceCentralDefectTrivialOuterR2
import Feit.CyclotomicMatchedCharacterTransport

/-! Source `fin:central-two-defect`, with the original ordinary rho and
literal full inverse image of the original subgroup of Out(T).

The central character, quotient character, common coefficient field, genuine
block and its defect, actual finite cover, invariant normal block, covering
block and defect group, factorization, and unique degree-qualified selector
are all constructed. Rationality of the lower character and the matched
coefficient representations follow from the checked coprime theorem.

Only individually reviewed general published character/block, realization
and reduction inputs remain explicit. No block, support, selected character,
factorization or matching conclusion appears as an input. The coefficient
convention is fixed before all these constructions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceCentralTwoDefectR2Final

open CentralDefectSylowCoverR2 ActualBrauerProjectionR2
open NavarroSpathLinearRelativeDefectInputR2 CentralPQuotientBlockInputR2
open ActualPIndexCoveringInputR2 ActualCentralDefectPublishedInputsR2
open ActualCentralDefectSelectorSignatureR2 ActualCentralDefectSelectorAssemblyR2

variable {T : Type} [Group T]

theorem ordinary_stabilizer (ρ : OrdinaryIrreducibleCharacter T) :
    SelectorStabilizerGeometryR2.automorphisms (Irr.ofOrdinary ρ) =
      ρ.automorphismStabilizer := by
  ext a
  exact Irr.automorphism_eq_self_iff a (Irr.ofOrdinary ρ)

variable [Finite T] [Group.IsPerfect T] [IsSimpleGroup (T ⧸ Subgroup.center T)]

/-- The literal central-two-defect proposition, conditional only on the
precise general published inputs stated here. The selected normal character
on the proper lower subgroup is rational. -/
theorem source_central_two_defect
    (C : GlobalBrauerResidueConvention 2)
    (hRelative : LinearRelativeDefectZeroInput.{0})
    (hzero : C.DefectZeroBlockInput) (hquot : CentralPQuotientInput 2 C.field)
    (hcover : UniqueCoveringInput 2 C.field)
    (hFactor : FactorizationInput 2 C.field)
    (hNS : ReductionSupportedSelectorStatement 2 C)
    (hSerre : C.SerreLatticeIndependenceInput) (htrace : C.NavarroStableTraceInput T)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (_hnonabelian : ¬ IsMulCommutative (T ⧸ Subgroup.center T))
    (hZ : Nat.card (Subgroup.center T) = 2)
    (ρ : OrdinaryIrreducibleCharacter T)
    (hfaithful : Function.Injective ρ.representation) (hrational : ρ.field = ⊥)
    (hdegree : NavarroSpathLinearRelativeDefectInputR2.primePart 2 ρ.degree =
      NavarroSpathLinearRelativeDefectInputR2.primePart 2 (Subgroup.center T).index)
    (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))
    (hB : B ≤ ρ.automorphismStabilizer.map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) :
    ∃ Q : CyclotomicMatchedPairRealization T ρ (B.comap (outerAutomorphismMap T)),
      Q.pair.alpha.field = ⊥ := by
  classical
  by_cases hBbot : B = ⊥
  · obtain ⟨Q, _, hQ⟩ := SourceCentralDefectTrivialOuterR2.exists_realization
      ρ hrational (hBrauer T) B hBbot
    exact ⟨Q, hQ⟩
  let : Nontrivial B := (Subgroup.nontrivial_iff_ne_bot B).mpr hBbot
  let : Representation.IsIrreducible ρ.representation := ρ.irreducible
  let : Nonempty (Fin ρ.dimension) := ⟨⟨0, ρ.degree_pos⟩⟩
  let χ := Irr.ofOrdinary ρ
  let R := ρ.representation
  have hχ : ∀ t, R.character t = χ t := fun _ => rfl
  have hχrat : χ.field = ⊥ := by simpa only [χ, Irr.field_ofOrdinary] using hrational
  have hB' : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map
      (outerAutomorphismMap T) := by
    simpa only [χ, ordinary_stabilizer] using hB
  obtain ⟨F, hF, b, _, hs, hd⟩ := SourceCentralDefectBlockR2.exists_central_defect_block
    ρ C hRelative hzero hquot hSerre htrace (hBrauer T)
    (hBrauer (T ⧸ Subgroup.center T)) hfaithful hZ hdegree
  let : NumberField F := hF
  let bN := SourceCentralDefectCoverBlockR2.normalBlock χ R hχ hfaithful B C b
  have hsN := SourceCentralDefectCoverBlockR2.normal_block_supported
    χ R hχ hfaithful B C hSerre F b hs
  have hdN := SourceCentralDefectCoverBlockR2.normal_block_defect
    χ R hχ hfaithful B C b hd
  obtain ⟨bE, D, hD, hfactor, hinter, hselection⟩ :=
    SourceCentralDefectSelectionR2.exists_actual_defect_and_selection
      χ R hχ hfaithful B C hcover hFactor hNS hSerre F bN hsN hdN
  obtain ⟨haction, _, ψ, _, _, hψrat, _, Y, _, P, hP, _, _, _, _⟩ :=
    exists_coprime_matched_pair_from_actual_defect χ R hχ hfaithful B D
      hB' hBtwo hZ hχrat bE hD hfactor hinter.le
      (twoDegreeType (normal χ R hχ hfaithful B)
        (SourceCentralDefectSelectionR2.centerImage χ R hχ hfaithful B) D)
      hselection (hBrauer (Ambient χ R hχ hfaithful B))
      (hBrauer (CentralDefectNormalizerGeometryR2.lower D))
      (hBrauer (normal χ R hχ hfaithful B ⊓
        CentralDefectNormalizerGeometryR2.lower D : Subgroup (Ambient χ R hχ hfaithful B)))
  have hnormal : (normalOrdinary χ R hχ hfaithful B).character =
      (ρ.pullbackOfEquiv (normalEquiv χ R hχ hfaithful B).symm).character := by
    funext n
    obtain ⟨t, rfl⟩ := (normalEquiv χ R hχ hfaithful B).surjective n
    rw [normalOrdinary_equiv]
    change χ t = ρ.character ((normalEquiv χ R hχ hfaithful B).symm
      (normalEquiv χ R hχ hfaithful B t))
    rw [MulEquiv.symm_apply_apply]
    rfl
  let Q : CyclotomicMatchedPairRealization T ρ (B.comap (outerAutomorphismMap T)) := {
    ambient := Ambient χ R hχ hfaithful B
    normal := normal χ R hχ hfaithful B
    lower := CentralDefectNormalizerGeometryR2.lower D
    normalEquiv := (normalEquiv χ R hχ hfaithful B).symm
    actionGroup := conjugationImage (normal χ R hχ hfaithful B)
    pair := P.withNormalCharacter _ hnormal.symm
    action_image := haction }
  refine ⟨Q, ?_⟩
  change P.alpha.field = ⊥
  rw [hP, Irr.realization_field, hψrat]

end Feit.SourceCentralTwoDefectR2Final
