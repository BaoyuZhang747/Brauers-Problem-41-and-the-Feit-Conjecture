import Feit.StableHeckeInvolutionFromSplitR30
import Feit.F4WholeCrossedHeckeInputR30

/-! Apply the derived normalization to the SAME original F4 Hecke datum.
The only crossed-algebra premise is the independent whole presentation and
split decomposition; its normalized stable involutions are conclusions. -/
noncomputable section
namespace Feit.F4StableHeckeInvolutionR30
open EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (B : Type*) [Ring B] [Algebra quadraticField B]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  (d : κ → Type*) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  [∀ a, Nonempty (d a)]

theorem stable_involution_of_whole
    (hwhole : F4WholeCrossedHeckeInputR30.Input sigma f hr D n H B d) :
    StableInvolutionInput sigma f hr D n H := by
  letI : ∀ i, Nonempty (n i) := fun i => ⟨H.coordinate i⟩
  obtain ⟨eta, heta, j, hj, hcross, hspan, hPhi⟩ := hwhole
  obtain ⟨Phi⟩ := hPhi
  change StableHeckeInvolutionInputR29.Input quadraticField n H.decomposition H.diagram
  exact StableHeckeInvolutionFromSplitR30.input_of_split_crossed quadraticField n d
    H.decomposition H.diagram eta heta j hj hcross hspan Phi

end Feit.F4StableHeckeInvolutionR30
