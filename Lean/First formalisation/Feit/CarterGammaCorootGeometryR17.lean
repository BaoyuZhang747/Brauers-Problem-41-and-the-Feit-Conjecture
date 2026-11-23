import Feit.CarterGammaReflectionCovarianceR17

/-! Actual Gamma coroots are distinct and transform by the dual reflection.
Finiteness and the proved action on Gamma supply injectivity; no assertion
that Gamma spans the entire original quotient is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaCorootGeometryR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

theorem relativeGamma_finite : (relativeGamma C hgeo longest J rho).Finite :=
  (Set.toFinite (Gamma C hgeo longest J rho)).image (relativeRoot C J)

theorem action_symm (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    (action C hBN hroot hgeo longest J rho q hq).symm =
      action C hBN hroot hgeo longest J rho q hq := by
  rw [action_eq_reflection, Module.reflection_symm]

theorem preReflection_mapsTo (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    Set.MapsTo (Module.preReflection q (coroot C hBN hroot hgeo longest J rho q hq))
      (relativeGamma C hgeo longest J rho) (relativeGamma C hgeo longest J rho) := by
  intro x hx
  have h := Set.mem_image_of_mem (action C hBN hroot hgeo longest J rho q hq) hx
  rw [action_image] at h
  simpa only [action_eq_reflection, Module.reflection_apply, Module.preReflection_apply] using h

theorem coroot_injective : Function.Injective
    (fun q : relativeGamma C hgeo longest J rho =>
      coroot C hBN hroot hgeo longest J rho q.1 q.2) := by
  letI : IsAddTorsionFree (X ⧸ C.rootSpan J) :=
    IsAddTorsionFree.of_module_rat _
  intro q r he
  change coroot C hBN hroot hgeo longest J rho q.1 q.2 =
    coroot C hBN hroot hgeo longest J rho r.1 r.2 at he
  apply Subtype.ext
  apply Module.eq_of_mapsTo_reflection_of_mem (relativeGamma_finite C hgeo longest J rho)
    (coroot_self C hBN hroot hgeo longest J rho q.1 q.2)
    (coroot_self C hBN hroot hgeo longest J rho r.1 r.2)
  · rw [← he]
    exact coroot_self C hBN hroot hgeo longest J rho q.1 q.2
  · rw [he]
    exact coroot_self C hBN hroot hgeo longest J rho r.1 r.2
  · exact preReflection_mapsTo C hBN hroot hgeo longest J rho q.1 q.2
  · exact preReflection_mapsTo C hBN hroot hgeo longest J rho r.1 r.2
  · exact r.2

theorem coroot_reflection (r : X ⧸ C.rootSpan J)
    (hr : r ∈ relativeGamma C hgeo longest J rho)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho) :
    coroot C hBN hroot hgeo longest J rho
      (action C hBN hroot hgeo longest J rho r hr q)
      (CarterPairGammaActionR16.relativeGamma_mapsTo C hBN hroot hgeo longest J rho
        (chosenWeyl C hBN hroot hgeo longest J rho r hr)
        (chosen_pair C hBN hroot hgeo longest J rho r hr) hq) =
      coroot C hBN hroot hgeo longest J rho q hq -
        (coroot C hBN hroot hgeo longest J rho q hq r) •
          coroot C hBN hroot hgeo longest J rho r hr := by
  have h := CarterGammaReflectionCovarianceR17.coroot_conjugate
    C hBN hroot hgeo longest J rho q hq
    (chosenWeyl C hBN hroot hgeo longest J rho r hr)
    (chosen_pair C hBN hroot hgeo longest J rho r hr)
  change coroot C hBN hroot hgeo longest J rho
      (action C hBN hroot hgeo longest J rho r hr q) _ =
    (coroot C hBN hroot hgeo longest J rho q hq).comp
      (action C hBN hroot hgeo longest J rho r hr).symm.toLinearMap at h
  rw [h, action_symm]
  apply LinearMap.ext
  intro x
  change coroot C hBN hroot hgeo longest J rho q hq
      (action C hBN hroot hgeo longest J rho r hr x) =
    coroot C hBN hroot hgeo longest J rho q hq x -
      coroot C hBN hroot hgeo longest J rho q hq r *
        coroot C hBN hroot hgeo longest J rho r hr x
  rw [action_eq_reflection, Module.reflection_apply, map_sub, map_smul]
  simp only [smul_eq_mul, mul_comm]

end Feit.CarterGammaCorootGeometryR17
