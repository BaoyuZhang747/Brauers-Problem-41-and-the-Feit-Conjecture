import Feit.CarterGammaWordMinimumR17

/-! The literal generated subgroup acts on the original quotient. Its
action agrees with each literal word of canonical Gamma reflections. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaWordActionR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaInvariantFormR17
open CarterGammaWordMinimumR17 InvolutionWordLengthR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)

local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "H" => generated s

theorem generated_le_invariant : H ≤ invariantGroup C hgeo longest J rho := by
  apply (Subgroup.closure_le _).mpr
  rintro w ⟨i, rfl⟩
  exact (chosenElement C hgeo longest J rho hBN hroot i (hT i i.property)).property

def actionHom : H →* (X ⧸ C.rootSpan J) ≃ₗ[ℚ] (X ⧸ C.rootSpan J) :=
  (quotientAction C hgeo longest J rho).comp
    (Subgroup.inclusion (generated_le_invariant C hBN hroot hgeo longest J rho T hT))

theorem actionHom_image (w : H) :
    (actionHom C hBN hroot hgeo longest J rho T hT w) ''
      relativeGamma C hgeo longest J rho = relativeGamma C hgeo longest J rho :=
  quotientAction_image C hgeo longest J rho
    ⟨w, generated_le_invariant C hBN hroot hgeo longest J rho T hT w.property⟩

theorem actionHom_word (word : List T) :
    actionHom C hBN hroot hgeo longest J rho T hT (wordElement s word) =
      (word.map (fun i : T => action C hBN hroot hgeo longest J rho i
        (hT i i.property))).prod := by
  induction word with
  | nil =>
    change actionHom C hBN hroot hgeo longest J rho T hT 1 = 1
    exact map_one _
  | cons i word ih =>
    let si : H := ⟨s i, Subgroup.subset_closure ⟨i, rfl⟩⟩
    have he : wordElement s (i :: word) = si * wordElement s word := rfl
    rw [he, map_mul, ih]
    rfl

theorem actionHom_reflection (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hm : chosenWeyl C hBN hroot hgeo longest J rho q hq ∈ H) :
    actionHom C hBN hroot hgeo longest J rho T hT ⟨_, hm⟩ =
      action C hBN hroot hgeo longest J rho q hq := rfl

end Feit.CarterGammaWordActionR17
