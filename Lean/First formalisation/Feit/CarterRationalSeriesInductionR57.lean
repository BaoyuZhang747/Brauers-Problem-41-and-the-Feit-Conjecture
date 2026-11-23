import Feit.CarterAssociatedSourceSupportInputR28
import Feit.VirtualDeterminant
import Feit.InductionConstituents

/-! The precise rational-series induction input, GM2020 Proposition3.3.20,
and its original constituent consequence. The source-series family and ED
must be the actual rational Lusztig series for the SAME dual semisimple
parameter, with the actual dual-Levi embeddings and ordinary HC induction.
The input records an integral virtual expansion supported in ED; it does
not supply the constituent-membership conclusion. No inhabitant or axiom
is asserted, and no arbitrary root-coordinate model is declared reductive.
The native deduction reuses existing coefficient orthogonality verbatim. -/
noncomputable section
set_option Elab.async false
namespace Feit.CarterRationalSeriesInductionR57
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  (sourceSeries : ∀ J : Finset I, Set (C.levi J → ℂ))
  (ED : Set (Irr G))

/-- Published induction in the integral span of the actual ambient series.
Only supported standard Levis and irreducible source models are used. -/
def SupportedInductionInput : Prop :=
  ∀ (J : Finset I) (hJ : J ⊆ b.support) (d : ℕ)
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)),
    IsIrreducible rho → rho.character ∈ sourceSeries J →
    ∃ v : VirtualCharacter G,
      (∀ chi ∈ v.support, chi ∈ ED) ∧
      VirtualCharacter.character v =
        (Representation.ind (C.parabolic b J).subtype
          (standardInflated C hgeo J hJ rho)).character

/-- Every nonzero constituent of this SAME supported induction lies in ED. -/
theorem original_constituent_mem
    (input : SupportedInductionInput C hgeo sourceSeries ED)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : IsIrreducible rho) (hsource : rho.character ∈ sourceSeries J)
    (chi : Irr G)
    (hocc : Feit.characterInnerProduct
      (Representation.ind (C.parabolic b J).subtype
        (standardInflated C hgeo J hJ rho)).character (chi : G → ℂ) ≠ 0) :
    chi ∈ ED := by
  obtain ⟨v, hv, htrace⟩ := input J hJ d rho hirr hsource
  apply hv chi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  have hp := VirtualCharacter.coefficient_eq_pairing v chi
  rw [htrace, characterInnerProduct_comm] at hp
  exact hocc (hp.trans (by simp [hz]))

end Feit.CarterRationalSeriesInductionR57
