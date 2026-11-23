import Feit.CentralDefectSourceNormalizerR2
import Feit.ActualBrauerProjectionR2

/-! The actual centralizer lies in every actual projection-defined defect
group of the constructed finite cover. Centrality and the 2-group property
were derived from the faithful representation and source center order.

The final normalizer join therefore no longer assumes centralizer containment.
E=TD and the central intersection remain explicit group hypotheses: this
module does not assert a covering block or the published defect geometry. -/

noncomputable section
namespace Feit.CentralDefectSylowCoverR2

variable {T V K : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  [Field K] [CharP K 2]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

theorem centralizer_le_actual_defect (hZ : Nat.card (Subgroup.center T) = 2)
    (b : ModularBlocks.Block K (Ambient χ R hχ hfaithful B))
    (D : Subgroup (Ambient χ R hχ hfaithful B))
    (hD : ActualBrauerProjectionR2.IsDefectGroupByProjection 2 b D) :
    Subgroup.centralizer
      (normal χ R hχ hfaithful B : Set (Ambient χ R hχ hfaithful B)) ≤ D :=
  ActualBrauerProjectionR2.central_p_subgroup_le b D _ hD
    (centralizer_isTwoGroup χ R hχ hfaithful B hZ)
    (centralizer_le_center χ R hχ hfaithful B)

/-- The genuine defect predicate discharges C_E(T)≤D; the two remaining
group facts are retained explicitly pending the covering-block theorem. -/
theorem source_normalizer_geometry_of_actual_defect
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) [Nontrivial B]
    (hZ : Nat.card (Subgroup.center T) = 2)
    (b : ModularBlocks.Block K (Ambient χ R hχ hfaithful B))
    (D : Subgroup (Ambient χ R hχ hfaithful B))
    (hD : ActualBrauerProjectionR2.IsDefectGroupByProjection 2 b D)
    (hfactor : normal χ R hχ hfaithful B ⊔ D = ⊤)
    (hintersection : normal χ R hχ hfaithful B ⊓ D ≤
      (Subgroup.center (normal χ R hχ hfaithful B)).map (normal χ R hχ hfaithful B).subtype) :
    MatchedPairGeometry (normal χ R hχ hfaithful B)
      (CentralDefectNormalizerGeometryR2.lower D) :=
  source_normalizer_geometry χ R hχ hfaithful B hB hBtwo D hfactor hintersection
    (centralizer_le_actual_defect χ R hχ hfaithful B hZ b D hD)

end Feit.CentralDefectSylowCoverR2
