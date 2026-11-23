import Feit.CarterGammaWeylCovarianceR17

/-! The canonical relative reflection equals each actual admissible wall
as an original Weyl element. Whole-quotient faithfulness removes the apparent
choice of wall/base before comparing the original coefficient operators. -/
noncomputable section
open scoped Classical
namespace Feit.CarterActualWallWeylR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem chosenWeyl_eq_actual (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (w : D.W) (hw : C.imageSimple w J = J)
    (hneg : relativeEquiv C J w hw q = -q)
    (hline : ∀ x, relativeEquiv C J w hw x - x ∈ Submodule.span ℚ {q}) :
    chosenWeyl C hBN hroot hgeo longest J rho q hq = w := by
  apply CarterFaithfulRelativeActionR17.eq_of_relativeEquiv_eq C J hJ _ w
    (chosen_pair C hBN hroot hgeo longest J rho q hq).1 hw
  exact action_eq_actual C hBN hroot hgeo longest J rho q hq w hw hneg hline

include hJ in
theorem chosenWeyl_eq_wall (base : P.Base) (a : I)
    (ha : a ∈ Gamma C hgeo longest J rho) (hJa : insert a J ⊆ base.support)
    (hw : C.imageSimple (wall C longest base J a) J = J)
    (hsq : wall C longest base J a ^ 2 = 1) :
    chosenWeyl C hBN hroot hgeo longest J rho (relativeRoot C J a)
      ⟨a, ha, rfl⟩ = wall C longest base J a := by
  apply chosenWeyl_eq_actual C hBN hroot hgeo longest J hJ rho _ _ _ hw
  · exact CarterRelativeWallNegationR16.wall_relativeRoot_neg
      C longest base J a hJa ha.1 hw hsq
  · exact CarterRelativeWallDisplacementR16.wall_relativeEquiv_sub_mem_span
      C longest base J a hJa hw

end Feit.CarterActualWallWeylR17
