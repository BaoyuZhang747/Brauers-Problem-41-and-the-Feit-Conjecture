import Feit.CyclicLiftFiniteCyclotomicModelR16
import Feit.CarterCuspidalEquivalenceR16
import Feit.CarterGammaCharacterR15

/-! Original Carter predicates for the lower restriction of ONE whole-Xi
finite cyclotomic realization. The old Brauer predicate is explicit on the
actual cyclic-lift carrier; it is not an additional Carter geometric fact. -/
noncomputable section
namespace Feit.CarterCyclotomicModelDataR16
open CarterSplitRootCarrierR14 CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open CyclicLiftFiniteCyclotomicModelR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (J : Finset I) (phi : MulAut G) (n : G) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Ξ : Representation ℂ (carrier phi (C.levi J) n) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Ξ (lowerHom phi (C.levi J) n l) = ρ l)
  (hirr : Representation.IsIrreducible ρ)
  (hB : BrauerRealisationInput (carrier phi (C.levi J) n))

local notation "K" => FiniteCyclotomicRealisation.field
  (model phi (C.levi J) n ρ Ξ hext hirr hB)
local notation "τ" => coordinateScalarExtension (algebraMap K ℂ)
  (lower phi (C.levi J) n ρ Ξ hext hirr hB)

theorem model_cuspidal (hcusp : Cuspidal C J ρ) : Cuspidal C J τ :=
  CarterCuspidalEquivalenceR16.cuspidal_of_equiv C J ρ τ
    (lowerComparison phi (C.levi J) n ρ Ξ hext hirr hB) hcusp

variable (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)

theorem model_Gamma : Gamma C hgeo longest J ρ = Gamma C hgeo longest J τ := by
  apply CarterGammaCharacterR15.Gamma_eq
  intro l
  exact congrFun (Representation.char_iso
    (lowerComparison phi (C.levi J) n ρ Ξ hext hirr hB)) l

theorem model_positiveRelativeGamma :
    positiveRelativeGamma C hgeo longest J ρ = positiveRelativeGamma C hgeo longest J τ := by
  apply CarterGammaCharacterR15.positiveRelativeGamma_eq
  intro l
  exact congrFun (Representation.char_iso
    (lowerComparison phi (C.levi J) n ρ Ξ hext hirr hB)) l

end Feit.CarterCyclotomicModelDataR16
