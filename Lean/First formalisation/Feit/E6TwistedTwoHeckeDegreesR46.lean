import Feit.E6TwistedTwoDegreeFixedR45

/-! The published rank-one degree ratio on the SAME two original constituents.
Geck--Malle 3.1.29(b), printed224, identifies the oriented degree ratio;
3.2.5, printed227, supplies a positive integral q-power in its connected-centre
or unipotent scope. The original cuspidal pair, relative A1 and induced-module
identification remain precise cited inputs. Unequal degrees, individual
coefficient fixedness and rationality are derived, not assumptions. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedTwoHeckeDegreesR46

variable {G : Type} [Group G] [Finite G]

theorem degree_ne (chi psi : Irr G) (q r : ℕ) (hq : 1 < q) (hr : 0 < r)
    (hGM : psi.degree = q ^ r * chi.degree ∨
      chi.degree = q ^ r * psi.degree) : chi.degree ≠ psi.degree := by
  have hpower : 1 < q ^ r := one_lt_pow₀ hq hr.ne'
  rcases hGM with h | h
  · apply ne_of_lt
    simpa only [one_mul, ← h] using
      Nat.mul_lt_mul_of_pos_right hpower chi.degree_pos
  · apply ne_of_gt
    simpa only [one_mul, ← h] using
      Nat.mul_lt_mul_of_pos_right hpower psi.degree_pos

theorem original_induced_rational (P : Subgroup G) (lambda : Irr P)
    (chi psi : Irr G) (q r : ℕ) (hq : 1 < q) (hr : 0 < r)
    (hGM : psi.degree = q ^ r * chi.degree ∨
      chi.degree = q ^ r * psi.degree)
    (hdecomp : inducedCharacterFunction P (lambda : P → ℂ) =
      fun g => chi g + psi g)
    (hG : BrauerRealisationInput G)
    (hlambda : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) p,
      sigma (lambda.closureValue p) = lambda.closureValue p) :
    chi.field = ⊥ ∧ psi.field = ⊥ :=
  E6TwistedTwoDegreeFixedR45.induced_two_rational P lambda chi psi
    (degree_ne chi psi q r hq hr hGM) hdecomp hG hlambda

end Feit.E6TwistedTwoHeckeDegreesR46
