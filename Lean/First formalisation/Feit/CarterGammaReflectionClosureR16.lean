import Feit.CarterPairGammaActionR16
import Feit.CarterRelativeWallNegationR16

/-! The literal relative Gamma admits its actual finite Weyl reflections and
is closed under negation. No normalization, reducedness or simple-base
structure of the projected roots is presumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaReflectionClosureR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterRelativeWallNegationR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem relativeEquiv_involutive (J : Finset I) (w : D.W)
    (hw : C.imageSimple w J = J) (hsquare : w ^ 2 = 1) :
    Function.Involutive (relativeEquiv C J w hw) := by
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro x
  change (C.rootSpan J).mkQ ((C.rootWeyl w) • ((C.rootWeyl w) • x)) =
    (C.rootSpan J).mkQ x
  rw [smul_smul, ← map_mul, ← pow_two, hsquare, map_one, one_smul]

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hBN hroot in
theorem exists_actual_reflection (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    ∃ (w : D.W) (hpair : pairStabilizes C J rho w),
      w ^ 2 = 1 ∧ Function.Involutive (relativeEquiv C J w hpair.1) ∧
      relativeEquiv C J w hpair.1 q = -q ∧
      (∀ x : X ⧸ C.rootSpan J, relativeEquiv C J w hpair.1 x - x ∈
        Submodule.span ℚ {q}) ∧
      (relativeEquiv C J w hpair.1) '' relativeGamma C hgeo longest J rho =
        relativeGamma C hgeo longest J rho := by
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨haJ, base, hJa, hsquare, hpair, hdeg⟩ := ha
  refine ⟨wall C longest base J a, hpair, hsquare,
    relativeEquiv_involutive C J _ hpair.1 hsquare, ?_, ?_, ?_⟩
  · exact wall_relativeRoot_neg C longest base J a hJa haJ hpair.1 hsquare
  · exact CarterRelativeWallDisplacementR16.wall_relativeEquiv_sub_mem_span
      C longest base J a hJa hpair.1
  · exact CarterPairGammaActionR16.image_relativeGamma
      C hBN hroot hgeo longest J rho _ hpair

include hBN hroot in
theorem neg_mem (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho) :
    -q ∈ relativeGamma C hgeo longest J rho := by
  obtain ⟨w, hp, _, _, hn, _, _⟩ :=
    exists_actual_reflection C hBN hroot hgeo longest J rho q hq
  have hm := CarterPairGammaActionR16.relativeGamma_mapsTo
    C hBN hroot hgeo longest J rho w hp hq
  rwa [hn] at hm

include hBN hroot in
theorem neg_mem_iff (q : X ⧸ C.rootSpan J) :
    -q ∈ relativeGamma C hgeo longest J rho ↔ q ∈ relativeGamma C hgeo longest J rho := by
  constructor
  · intro hq
    simpa only [neg_neg] using neg_mem C hBN hroot hgeo longest J rho (-q) hq
  · exact neg_mem C hBN hroot hgeo longest J rho q

end Feit.CarterGammaReflectionClosureR16
