import Feit.CarterSplitRootCarrierR14
import Feit.PrincipalLineCoefficientTransportR21

/-! Coefficient conjugation preserves the actual original pair stabilizer.
For an order-five line the coefficient power is derived from that same line.
No domain Frobenius, dual parameter or constituent-label law is assumed. -/

noncomputable section

namespace Feit.CarterPrincipalCoefficientPairsR21
open CarterSplitRootCarrierR14 PrincipalLineCoefficientTransportR21

theorem coefficient_character {L : Type*} [Group L]
    (lam : L →* ℂˣ) (σ : ℂ ≃+* ℂ) (l : L) :
    (linearCharacterRepresentation (coefficientLine lam σ)).character l =
      σ ((linearCharacterRepresentation lam).character l) := by
  change (OrdinaryIrreducibleCharacter.ofLinearCharacter (coefficientLine lam σ)).character l =
    σ ((OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character l)
  rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  rfl

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (J : Finset I) (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)

/-- The same Weyl element stabilizes the coefficient image exactly when it
stabilizes the original line. The original Levi membership witness is retained. -/
theorem pairStabilizes_coefficient_iff (w : D.W) :
    pairStabilizes C J (linearCharacterRepresentation (coefficientLine lam σ)) w ↔
      pairStabilizes C J (linearCharacterRepresentation lam) w := by
  constructor
  · rintro ⟨hi, h, hc⟩
    refine ⟨hi, h, fun l => ?_⟩
    apply σ.injective
    rw [← coefficient_character lam σ, ← coefficient_character lam σ]
    exact hc l
  · rintro ⟨hi, h, hc⟩
    refine ⟨hi, h, fun l => ?_⟩
    rw [coefficient_character lam σ, coefficient_character lam σ]
    exact congrArg σ (hc l)

/-- One exponent derived from the actual order-five line works for every
original Weyl element; no equality of stabilizers is supplied. -/
theorem exists_power_pairStabilizes (horder : orderOf lam = 5) :
    ∃ u : ℕ, u < 5 ∧ u.Coprime 5 ∧ coefficientLine lam σ = lam ^ u ∧
      ∀ w : D.W, pairStabilizes C J (linearCharacterRepresentation (lam ^ u)) w ↔
        pairStabilizes C J (linearCharacterRepresentation lam) w := by
  obtain ⟨u, hu, hcop, hline⟩ :=
    LinearCharacterFifthFieldR21.exists_coefficient_power lam horder σ.toRatAlgEquiv
  change coefficientLine lam σ = lam ^ u at hline
  refine ⟨u, hu, hcop, hline, ?_⟩
  rw [← hline]
  exact pairStabilizes_coefficient_iff C J lam σ

end Feit.CarterPrincipalCoefficientPairsR21
