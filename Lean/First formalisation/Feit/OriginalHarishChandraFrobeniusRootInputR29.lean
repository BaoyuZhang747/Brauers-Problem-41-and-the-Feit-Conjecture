import Feit.CarterConnectedCentreFixedPairR28

/-! The independently cited final clause of Corollary 4.13.

Interpret `C`, `J`, `rho`, `hgeo` as the original rational-point root datum,
Levi, unipotent cuspidal representation and parabolic projection. `UG` is the
actual unipotent family of the original group, and `omegaG` its Frobenius
root-of-unity function in Geck--Malle 4.2.21. `sourceRoot` is the Frobenius
root of the original source character. These are explicit source-to-object
interpretations, not consequences of an arbitrary abstract RootCoordinates.

Geck--Malle 3.3.21 with 2.6.1 gives unipotence of every occurring constituent;
4.2.23 gives equality of its root with the source root. The original central
quotient identifies Borel and Deligne--Lusztig varieties equivariantly with
Frobenius, so the actual source root agrees with the `xi` of the prescribed
adjoint-quotient cohomology. This geometric interpretation is stronger than
bare equality of inflated characters and remains separate from this input.
No full scalar-field claim, extension or coefficient return is included.
-/
noncomputable section

namespace Feit.OriginalHarishChandraFrobeniusRootInputR29

set_option Elab.async false

open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

/-- Published universal compatibility on the exact original induced character. -/
def Input (hgeo : StandardLeviSplits C) (J : Finset I) (hJ : J ⊆ b.support)
    {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (_hirr : IsIrreducible rho) (_hcusp : Cuspidal C J rho)
    (UG : Set (Irr G)) (omegaG : UG → ℂ) (sourceRoot : ℂ) : Prop :=
  ∀ chi : Irr G,
    Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J))
        (standardInflated C hgeo J hJ rho)).character (chi : G → ℂ) ≠ 0 →
      ∃ hU : chi ∈ UG, omegaG ⟨chi, hU⟩ = sourceRoot

#check Input

end Feit.OriginalHarishChandraFrobeniusRootInputR29
