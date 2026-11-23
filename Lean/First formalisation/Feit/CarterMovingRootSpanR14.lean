import Feit.CarterSplitRootCarrierR14

/-! The actual Weyl map between two different simple-root spans and their
literal quotient spaces. No root-subgroup identification, BN consequence,
moving-base positivity or Gamma covariance is assumed. -/
noncomputable section
namespace Feit.CarterMovingRootSpanR14
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem span_mapsTo (J : Finset I) (w : D.W) :
    C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl w))
      (C.rootSpan (C.imageSimple w J)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  change (C.rootWeyl w) • P.root a ∈ C.rootSpan (C.imageSimple w J)
  rw [P.weylGroup_apply_root]
  exact Submodule.subset_span ⟨C.act w a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩

theorem span_mapsTo_inv (J : Finset I) (w : D.W) :
    C.rootSpan (C.imageSimple w J) ≤
      Submodule.comap (P.weylGroupRootRep (C.rootWeyl w⁻¹)) (C.rootSpan J) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  change (C.rootWeyl w⁻¹) • P.root a ∈ C.rootSpan J
  rw [P.weylGroup_apply_root]
  obtain ⟨z, hz, hza⟩ := Finset.mem_map.mp ha
  have hi : C.act w⁻¹ a = z := by
    rw [← hza]
    simp [RootCoordinates.act]
  exact Submodule.subset_span ⟨z, hz, congrArg P.root hi.symm⟩

theorem rootSpan_map (J : Finset I) (w : D.W) :
    (C.rootSpan J).map (P.weylGroupRootRep (C.rootWeyl w)) =
      C.rootSpan (C.imageSimple w J) := by
  apply le_antisymm
  · exact Submodule.map_le_iff_le_comap.mpr (span_mapsTo C J w)
  · intro x hx
    refine ⟨P.weylGroupRootRep (C.rootWeyl w⁻¹) x, span_mapsTo_inv C J w hx, ?_⟩
    change (C.rootWeyl w) • ((C.rootWeyl w⁻¹) • x) = x
    simp only [map_inv, smul_smul, mul_inv_cancel, one_smul]

theorem rootsIn_act_iff (J : Finset I) (w : D.W) (a : I) :
    C.act w a ∈ C.rootsIn (C.imageSimple w J) ↔ a ∈ C.rootsIn J := by
  change P.root (C.act w a) ∈ C.rootSpan (C.imageSimple w J) ↔
    P.root a ∈ C.rootSpan J
  have hr : (C.rootWeyl w) • P.root a = P.root (C.act w a) :=
    P.weylGroup_apply_root (C.rootWeyl w) a
  constructor
  · intro h
    have hi := span_mapsTo_inv C J w h
    change (C.rootWeyl w⁻¹) • P.root (C.act w a) ∈ C.rootSpan J at hi
    rw [← hr] at hi
    simpa only [map_inv, smul_smul, inv_mul_cancel, one_smul] using hi
  · intro h
    have hi := span_mapsTo C J w h
    change (C.rootWeyl w) • P.root a ∈ C.rootSpan (C.imageSimple w J) at hi
    rwa [hr] at hi

def quotientMap (J : Finset I) (w : D.W) :
    (X ⧸ C.rootSpan J) →ₗ[ℚ] (X ⧸ C.rootSpan (C.imageSimple w J)) :=
  (C.rootSpan J).mapQ (C.rootSpan (C.imageSimple w J))
    (P.weylGroupRootRep (C.rootWeyl w)) (span_mapsTo C J w)

theorem quotientMap_mk (J : Finset I) (w : D.W) (x : X) :
    quotientMap C J w ((C.rootSpan J).mkQ x) =
      (C.rootSpan (C.imageSimple w J)).mkQ ((C.rootWeyl w) • x) := rfl

theorem quotientMap_root (J : Finset I) (w : D.W) (a : I) :
    quotientMap C J w (relativeRoot C J a) =
      relativeRoot C (C.imageSimple w J) (C.act w a) := by
  rw [relativeRoot, quotientMap_mk, P.weylGroup_apply_root]
  rfl

def movingEquiv (J : Finset I) (w : D.W) :
    (X ⧸ C.rootSpan J) ≃ₗ[ℚ] (X ⧸ C.rootSpan (C.imageSimple w J)) :=
  Submodule.Quotient.equiv (C.rootSpan J) (C.rootSpan (C.imageSimple w J))
    (DistribMulAction.toLinearEquiv ℚ X (C.rootWeyl w)) (by
      change (C.rootSpan J).map (P.weylGroupRootRep (C.rootWeyl w)) = _
      exact rootSpan_map C J w)

theorem movingEquiv_root (J : Finset I) (w : D.W) (a : I) :
    movingEquiv C J w (relativeRoot C J a) =
      relativeRoot C (C.imageSimple w J) (C.act w a) :=
  quotientMap_root C J w a

end Feit.CarterMovingRootSpanR14
