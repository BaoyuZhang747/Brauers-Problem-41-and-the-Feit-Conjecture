import Feit.CarterTransportedIrreducibleR15
import Feit.LinearCharacters
import Feit.ComplementQuotientLines

/-! The actual transported principal representation remains the line of
the transported torus character. Surjectivity of the SAME conjugate Levi
map preserves its exact order, including order five, without choosing a
new line or supplying a character-transport compatibility equation. -/
noncomputable section
namespace Feit.CarterTransportedPrincipalLineR19
open CarterSplitRootCarrierR14 CarterArbitraryMovingThetaR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def transportedLine (J K : Finset I) (n : G)
    (hn : ∀ l : C.levi K, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    (lam : C.levi J →* ℂˣ) : C.levi K →* ℂˣ :=
  lam.comp (conjugateLeviMap C J K n hn)

theorem transportedRho_linear (J K : Finset I) (n : G)
    (hn : ∀ l : C.levi K, (MulAut.conj n⁻¹) (l : G) ∈ C.levi J)
    (lam : C.levi J →* ℂˣ) :
    transportedRho C J K n hn (linearCharacterRepresentation lam) =
      linearCharacterRepresentation (transportedLine C J K n hn lam) := rfl

theorem orderOf_transportedLine {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : CarterOriginalBaseFactProposalsR14.RootTransporterCorrespondence C)
    (J K : Finset I) (w : D.W) (hw : C.imageSimple w J = K)
    (a : D.N) (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w)
    (lam : C.levi J →* ℂˣ) :
    orderOf (transportedLine C J K (a : G)
      (inverse_levi_mem C hBN hroot J K w hw a ha) lam) = orderOf lam :=
  ComplementQuotientLines.orderOf_comp_of_surjective
    (conjugateLeviMap C J K (a : G) (inverse_levi_mem C hBN hroot J K w hw a ha))
    (CarterTransportedIrreducibleR15.conjugateLeviMap_surjective
      C hBN hroot J K w hw a ha) lam

end Feit.CarterTransportedPrincipalLineR19
