import Feit.CarterDistinguishedGroupCellsR17
import Feit.CarterDistinguishedCellVanishingR17

/-! Only cells containing an original cuspidal-pair stabilizer can contribute
to the actual coinduced endomorphism decomposition. Representatives, minimality
and all vanishing geometry are derived, not supplied. -/
noncomputable section
namespace Feit.CarterOriginalCellVanishingR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CoinducedDoubleCosetDecompositionR16 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {d : ℕ} (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))

def retained (c : Cell (C.parabolic b J)) : Prop :=
  ∃ w : D.W, pairStabilizes C J ρ w ∧
    cellOf (C.parabolic b J) (C.representative w) = c

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hcomm : OrderedCommutators C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hJ : J ⊆ b.support) [Representation.IsIrreducible ρ] (hcusp : Cuspidal C J ρ)

include hBN hproduct hcomm hroot pin hcusp in
theorem component_eq_zero_of_not_retained (c : Cell (C.parabolic b J))
    (hc : ¬ retained C J ρ c) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    ∀ A : Representation.IntertwiningMap
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ))
      (Representation.coind (C.parabolic b J).subtype
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)),
      component (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ)
        c A = 0 := by
  revert hc
  refine Quotient.inductionOn c ?_
  intro g hc
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  intro A
  change component (C.parabolic b J) _ (cellOf (C.parabolic b J) g) A = 0
  obtain ⟨w, hcell, hw, hinv⟩ :=
    CarterDistinguishedGroupCellsR17.exists_distinguished_cell C hBN hproduct hroot pin hgeo J hJ g
  have hnot : ¬ pairStabilizes C J ρ w := fun hp => hc ⟨w, hp, hcell.symm⟩
  rw [hcell]
  exact CarterDistinguishedCellVanishingR17.component_eq_zero_of_not_pair
    C hBN hproduct hcomm hroot hgeo J hJ ρ hcusp w hw hinv hnot A

end Feit.CarterOriginalCellVanishingR17
