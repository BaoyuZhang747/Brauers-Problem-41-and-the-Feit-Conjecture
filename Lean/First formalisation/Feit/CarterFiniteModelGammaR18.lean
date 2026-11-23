import Feit.CarterCyclotomicModelDataR16
import Feit.CarterGammaCanonicalReflectionR17
import Feit.CarterFaithfulRelativeActionR17
import Feit.PositiveExtremeRayR17

/-! The ONE whole-Xi model has the same relative Gamma vectors and extreme
positive rays. Its canonical reflection is the original Weyl element, proved
by faithfulness on the whole quotient rather than assumed compatibility. -/
noncomputable section
namespace Feit.CarterFiniteModelGammaR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftFiniteCyclotomicModelR16 CyclicLiftQuotientR14
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (J : Finset I) (phi : MulAut G) (n : G) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Ξ : Representation ℂ (carrier phi (C.levi J) n) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom phi (C.levi J) n l) = ρ l)
  (hirr : Representation.IsIrreducible ρ)
  (hB : BrauerRealisationInput (carrier phi (C.levi J) n))
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)

local notation "K" => FiniteCyclotomicRealisation.field
  (model phi (C.levi J) n ρ Ξ hext hirr hB)
local notation "τ" => coordinateScalarExtension (algebraMap K ℂ)
  (lower phi (C.levi J) n ρ Ξ hext hirr hB)

theorem relativeGamma_eq :
    relativeGamma C hgeo longest J ρ = relativeGamma C hgeo longest J τ := by
  apply CarterGammaCharacterR15.relativeGamma_eq
  intro l
  exact congrFun (Representation.char_iso
    (lowerComparison phi (C.levi J) n ρ Ξ hext hirr hB)) l

theorem mapped_mem (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J ρ) :
    q ∈ relativeGamma C hgeo longest J τ := by
  rw [← relativeGamma_eq C J phi n ρ Ξ hext hirr hB hgeo longest]
  exact hq

theorem mapped_extreme (q : X ⧸ C.rootSpan J)
    (hq : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest J ρ) q) :
    PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest J τ) q := by
  rw [← CarterCyclotomicModelDataR16.model_positiveRelativeGamma
    C J phi n ρ Ξ hext hirr hB hgeo longest]
  exact hq

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hJ : J ⊆ b.support)

include hJ in
theorem chosenWeyl_eq (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J ρ) :
    chosenWeyl C hBN hroot hgeo longest J τ q
        (mapped_mem C J phi n ρ Ξ hext hirr hB hgeo longest q hq) =
      chosenWeyl C hBN hroot hgeo longest J ρ q hq := by
  have hq' := mapped_mem C J phi n ρ Ξ hext hirr hB hgeo longest q hq
  apply CarterFaithfulRelativeActionR17.eq_of_relativeEquiv_eq C J hJ _ _
    (chosen_pair C hBN hroot hgeo longest J τ q hq').1
    (chosen_pair C hBN hroot hgeo longest J ρ q hq).1
  exact action_eq_actual C hBN hroot hgeo longest J τ q hq'
    (chosenWeyl C hBN hroot hgeo longest J ρ q hq)
    (chosen_pair C hBN hroot hgeo longest J ρ q hq).1
    (action_neg C hBN hroot hgeo longest J ρ q hq)
    (action_line C hBN hroot hgeo longest J ρ q hq)

end Feit.CarterFiniteModelGammaR18
