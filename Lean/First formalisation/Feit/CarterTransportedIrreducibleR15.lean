import Feit.CarterArbitraryMovingThetaR15
import Feit.CharacterTransport

/-! Irreducibility on the original coefficient space after transport by an
actual normalizer lift. Surjectivity of the acting-group map is derived from
the actual Levi conjugation; no representation equivalence is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterTransportedIrreducibleR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem conjugateLeviMap_surjective {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C)
    (J K : Finset I) (w : D.W) (hw : C.imageSimple w J = K)
    (a : D.N) (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) :
    Function.Surjective (conjugateLeviMap C J K (a : G)
      (inverse_levi_mem C hBN hroot J K w hw a ha)) := by
  intro l
  have hmem : (MulAut.conj (a : G)) (l : G) ∈ C.levi K := by
    rw [← levi_conjugate_lift C hBN hroot J K w hw a ha]
    exact Subgroup.mem_map.mpr ⟨(l : G), l.property, rfl⟩
  refine ⟨⟨(MulAut.conj (a : G)) (l : G), hmem⟩, ?_⟩
  apply Subtype.ext
  change (a : G)⁻¹ * ((a : G) * (l : G) * (a : G)⁻¹) * ((a : G)⁻¹)⁻¹ = (l : G)
  group

theorem transportedRho_isIrreducible_iff {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C)
    (J K : Finset I) (w : D.W) (hw : C.imageSimple w J = K)
    (a : D.N) (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Representation.IsIrreducible (transportedRho C J K (a : G)
      (inverse_levi_mem C hBN hroot J K w hw a ha) rho) ↔
      Representation.IsIrreducible rho :=
  Feit.isIrreducible_comp_iff_of_surjective rho
    (conjugateLeviMap C J K (a : G) (inverse_levi_mem C hBN hroot J K w hw a ha))
    (conjugateLeviMap_surjective C hBN hroot J K w hw a ha)

end Feit.CarterTransportedIrreducibleR15
