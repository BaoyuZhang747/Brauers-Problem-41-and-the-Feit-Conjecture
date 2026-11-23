import Feit.MarkedLinearLeviActionFactorsR6
import Feit.MarkedScalarFixedRankReturnsR6
import Feit.SourceLinearCommonLevelReturnsR6

/-! The same original marked GL label and its actual Levi character have
exactly the same determinant selftwists and coefficient returns. The lower
characters use the original psi and the actual norm-descended labels.
No Harish-Chandra coefficient or return compatibility is assumed. -/

noncomputable section
namespace Feit.MarkedLinearCanonicalReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6
open MarkedLinearLeviCharactersR6 MarkedLinearLeviActionFactorsR6
open GreenAllRankCharactersR6 GreenAllRankActionsR6
open SourceLinearCommonLevelReturnsR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam

include hsep

theorem levi_return_scalar_iff
    (hLevi : BrauerRealisationInput (levi F
      (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
        (leviLine F L l v (linearPairing F L p psi 1 Nat.one_pos c)) ↔
      SourceScalarCyclotomicLabelsR6.linearScalarPower F L p psi n sigma lam =
        linearScalarAction F L p psi n c lam := by
  change Irr.galoisConjugate hLevi sigma (canonical F L l v h hb hJordan hGL _ _) =
    (canonical F L l v h hb hJordan hGL _ _).twist _ ↔ _
  rw [canonical_return_iff F L l v h hb hJordan hGL hsep]
  change (FiniteTorusCyclotomicLabelsR6.linearLabels F L l sigma
      (ownLevel F L p psi n l (outsideRank_le L _ _ _ Lambda mu lam hdom) (outsideLabels L _ _ _ Lambda lam)) =
    FiniteTorusDeterminantLabelsR5.linearLabels F L l (linearPairing F L p psi 1 Nat.one_pos c)
      (ownLevel F L p psi n l (outsideRank_le L _ _ _ Lambda mu lam hdom) (outsideLabels L _ _ _ Lambda lam)) ∧
    FiniteTorusCyclotomicLabelsR6.linearLabels F L v sigma
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam)) =
    FiniteTorusDeterminantLabelsR5.linearLabels F L v (linearPairing F L p psi 1 Nat.one_pos c)
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam))) ↔ _
  rw [ownLevel_return_iff, ownLevel_return_iff]
  exact (MarkedScalarFixedRankReturnsR6.power_eq_scalar_iff F L p psi (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (commonLevel n) (commonLevel_pos n) n Lambda mu lam sigma c).symm

theorem levi_selftwist_scalar_iff (c : fixedTorus (scalarFrobenius F L) 1) :
    (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
      (leviLine F L l v (linearPairing F L p psi 1 Nat.one_pos c)) =
      leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom ↔
      linearScalarAction F L p psi n c lam = lam := by
  change (canonical F L l v h hb hJordan hGL _ _).twist _ =
    canonical F L l v h hb hJordan hGL _ _ ↔ _
  rw [canonical_selftwist_iff F L l v h hb hJordan hGL hsep]
  change (FiniteTorusDeterminantLabelsR5.linearLabels F L l (linearPairing F L p psi 1 Nat.one_pos c)
      (ownLevel F L p psi n l (outsideRank_le L _ _ _ Lambda mu lam hdom) (outsideLabels L _ _ _ Lambda lam)) =
      ownLevel F L p psi n l (outsideRank_le L _ _ _ Lambda mu lam hdom) (outsideLabels L _ _ _ Lambda lam) ∧
    FiniteTorusDeterminantLabelsR5.linearLabels F L v (linearPairing F L p psi 1 Nat.one_pos c)
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam)) =
      ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam)) ↔ _
  rw [ownLevel_selftwist_iff, ownLevel_selftwist_iff]
  exact (MarkedScalarFixedRankReturnsR6.scalar_eq_self_iff F L p psi (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (commonLevel n) (commonLevel_pos n) n Lambda mu lam c).symm

theorem return_iff (hG : BrauerRealisationInput ((Matrix (Fin n) (Fin n) F)ˣ))
    (hLevi : BrauerRealisationInput (levi F
      (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    Irr.galoisConjugate hG sigma
        (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)) =
      (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)).twist
        (DeterminantTorusCharactersR5.linearLine F L (Fin n) ell) ↔
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist (leviLine F L l v ell) := by
  obtain ⟨c, rfl⟩ := (linearPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [linearFull_return_iff h hb hJordan hGL F L hsep,
    levi_return_scalar_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom]
  rw [← SourceScalarCyclotomicLabelsR6.linearLabelsEquiv_power, ← linearLabelsEquiv_scalar]
  exact (linearLabelsEquiv F L p psi n).injective.eq_iff

theorem selftwist_iff (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)).twist
      (DeterminantTorusCharactersR5.linearLine F L (Fin n) ell) =
      linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam) ↔
    (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist (leviLine F L l v ell) =
      leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom := by
  obtain ⟨c, rfl⟩ := (linearPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [linearFull_twist_eq_self_iff h hb hJordan hGL F L hsep,
    levi_selftwist_scalar_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom]
  rw [← linearLabelsEquiv_scalar]
  exact (linearLabelsEquiv F L p psi n).injective.eq_iff

end Feit.MarkedLinearCanonicalReturnsR6
