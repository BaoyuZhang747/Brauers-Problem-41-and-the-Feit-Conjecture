import Feit.CarterSplitRootCarrierR14

/-! The same Weyl action on the literal quotient by the original simple-root span.
No Gamma invariance, projection injectivity or positivity identification is assumed
by the construction of the quotient equivalence. -/
noncomputable section
namespace Feit.CarterRelativeActionR14
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem span_stable (J : Finset I) (w : D.W) (hw : C.imageSimple w J = J) :
    C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl w))
      (C.rootSpan J) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  change (C.rootWeyl w) • P.root a ∈ C.rootSpan J
  rw [P.weylGroup_apply_root]
  apply Submodule.subset_span
  refine ⟨C.act w a, ?_, rfl⟩
  have hm : C.act w a ∈ C.imageSimple w J := Finset.mem_map.mpr ⟨a, ha, rfl⟩
  rw [hw] at hm
  exact hm

theorem span_stable_inv (J : Finset I) (w : D.W) (hw : C.imageSimple w J = J) :
    C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl w⁻¹))
      (C.rootSpan J) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  change (C.rootWeyl w⁻¹) • P.root a ∈ C.rootSpan J
  rw [P.weylGroup_apply_root]
  have hm : a ∈ C.imageSimple w J := by rw [hw]; exact ha
  obtain ⟨z, hz, hza⟩ := Finset.mem_map.mp hm
  have hi : C.act w⁻¹ a = z := by
    rw [← hza]
    simp [RootCoordinates.act]
  exact Submodule.subset_span ⟨z, hz, congrArg P.root hi.symm⟩

theorem relativeAction_mk (J : Finset I) (w : D.W)
    (h : C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl w))
      (C.rootSpan J)) (x : X) :
    relativeAction C J w h ((C.rootSpan J).mkQ x) =
      (C.rootSpan J).mkQ ((C.rootWeyl w) • x) := rfl

theorem relativeAction_root (J : Finset I) (w : D.W)
    (h : C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl w))
      (C.rootSpan J)) (a : I) :
    relativeAction C J w h (relativeRoot C J a) =
      relativeRoot C J (C.act w a) := by
  rw [relativeRoot, relativeAction_mk, P.weylGroup_apply_root]
  rfl

theorem relativeAction_mul (J : Finset I) (w v : D.W)
    (hw : C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl w))
      (C.rootSpan J))
    (hv : C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl v))
      (C.rootSpan J))
    (hwv : C.rootSpan J ≤ Submodule.comap (P.weylGroupRootRep (C.rootWeyl (w * v)))
      (C.rootSpan J)) :
    relativeAction C J (w * v) hwv =
      (relativeAction C J w hw).comp (relativeAction C J v hv) := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro x
  change (C.rootSpan J).mkQ ((C.rootWeyl (w * v)) • x) =
    (C.rootSpan J).mkQ ((C.rootWeyl w) • ((C.rootWeyl v) • x))
  rw [map_mul, mul_smul]

def relativeEquiv (J : Finset I) (w : D.W) (hw : C.imageSimple w J = J) :
    (X ⧸ C.rootSpan J) ≃ₗ[ℚ] (X ⧸ C.rootSpan J) := by
  refine LinearEquiv.ofLinearMap
    (relativeAction C J w (span_stable C J w hw))
    (relativeAction C J w⁻¹ (span_stable_inv C J w hw)) ?_ ?_
  · apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q ?_
    intro x
    change (C.rootSpan J).mkQ ((C.rootWeyl w) • ((C.rootWeyl w⁻¹) • x)) =
      (C.rootSpan J).mkQ x
    simp only [map_inv, smul_smul, mul_inv_cancel, one_smul]
  · apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q ?_
    intro x
    change (C.rootSpan J).mkQ ((C.rootWeyl w⁻¹) • ((C.rootWeyl w) • x)) =
      (C.rootSpan J).mkQ x
    simp only [map_inv, smul_smul, inv_mul_cancel, one_smul]

theorem relativeEquiv_root (J : Finset I) (w : D.W)
    (hw : C.imageSimple w J = J) (a : I) :
    relativeEquiv C J w hw (relativeRoot C J a) =
      relativeRoot C J (C.act w a) :=
  relativeAction_root C J w (span_stable C J w hw) a

end Feit.CarterRelativeActionR14
