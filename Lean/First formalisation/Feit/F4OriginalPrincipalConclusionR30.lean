import Feit.F4OriginalLowerMatchedR30
import Feit.F4OriginalStableQuadraticUpperR30
import Feit.F4OriginalNonstableUpperR30
import Feit.F4StableHeckeInvolutionR30

/-! The original F4 principal-series manuscript conclusion. The stable case
uses the quadratic primitive model and derives its normalized involution from
the whole crossed Hecke algebra. The nonstable case uses the rational square
extension. Both cases construct the relation at the actual full character
stabilizer with the original fixed C8. Only precise independent background
dictionaries and standard Brauer realization remain conditional inputs. -/
noncomputable section
namespace Feit.F4OriginalPrincipalConclusionR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open CyclicAutomorphismAmbient

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
  (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
  (hEight : FixedEightInput sigma)
  (B : Type*) [Ring B] [Algebra quadraticField B]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  (d : κ → Type*) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  [∀ a, Nonempty (d a)]

local notation "phi" => automorphism sigma (2 * f) hr

variable (hBA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))
  (hBH : ∀ L : Subgroup (Ambient (automorphism sigma (2 * f) hr)), BrauerRealisationInput L)
  (hBA2 : BrauerRealisationInput (Ambient ((automorphism sigma (2 * f) hr) ^ 2)))
  (hBH2 : ∀ L : Subgroup (Ambient ((automorphism sigma (2 * f) hr) ^ 2)), BrauerRealisationInput L)

include hQFull A hEight hBA hBH hBA2 hBH2 in
theorem exists_original_principal_matched
    (hwhole : F4WholeCrossedHeckeInputR30.Input sigma f hr D n H B d)
    (chi : Irr (fixed sigma (2 * f))) (hchi : Principal sigma f hr D chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      chi.realization (characterStabilizer chi)) := by
  classical
  by_cases hinv : ∀ g, chi (phi g) = chi g
  · have hStable := F4StableHeckeInvolutionR30.stable_involution_of_whole
      sigma f hr D n H B d hwhole
    obtain ⟨i, Rk, t, hRk, R, hRmodel, hirr, hRnormal, hRfixed⟩ :=
      F4OriginalStableQuadraticUpperR30.exists_stable_upper
        sigma f hr D n H QFull hQFull hStable A.order chi hchi hinv
    exact F4OriginalLowerMatchedR30.stable_matched sigma f hr A hEight chi
      R hirr hRnormal hRfixed hinv hBA hBH
  · obtain ⟨hinertia, R, hirr, hRnormal, hRfixed⟩ :=
      F4OriginalNonstableUpperR30.exists_nonstable_upper
        sigma f hr D n H QFull hQFull A.order chi hchi hinv
    exact F4OriginalLowerMatchedR30.nonstable_matched sigma f hr A hEight chi D n H
      hchi hinv R hirr hRnormal hRfixed hBA2 hBH2

end Feit.F4OriginalPrincipalConclusionR30
