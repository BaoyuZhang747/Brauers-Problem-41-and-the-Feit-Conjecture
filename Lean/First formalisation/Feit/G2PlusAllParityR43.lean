import Feit.G2PlusOriginalOddConclusionR29
import Feit.G2PlusOriginalEvenConclusionR30

/-!
The whole original `exc:g2-plus` conclusion, including both parities.

The supplied character is the same original G2[1] throughout. Rationality,
invariance, the original fixed-group recognition and order formulas are the
published dictionary. The odd local input is Dudas--Malle Proposition4.1(b);
the even inputs are Dudas2018 Exercise5.7, Dudas--Malle Lemma4.2, and Serre's
lattice independence. Neither an upper extension on the full automorphism
group nor a matched-pair conclusion is a premise. The existing native branch
constructions supply these. In particular the even principal-block input is
only requested when f is even.

This theorem does not assert the whole G2 family: its original character
dictionary is specifically G2[1]. Its parity union is no longer just a saved
original-application review.
-/
noncomputable section
set_option Elab.async false

namespace Feit.G2PlusAllParityR43
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open G2OriginalPrincipalInterfacesR28 G2PlusEvenFixedSubgroupR30

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma (2 * f))]

local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)
local notation "S" => fixed sigma (2 * f)

/-- The entire original G2[1] proposition, with the lower field retained:
it is rational for even f and the cubic cyclotomic field for odd f. -/
theorem original_realization
    (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))
    (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (chi : Irr S) (hrat : chi.field = ⊥)
    (hinv : ∀ g : S, chi (phi g) = chi g)
    (hcard : Nat.card S = (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hOdd : G2PlusOddExceptionalInputR29.Input sigma f
      (Nat.mul_pos (by decide) hf) chi)
    (hDM : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
      DudasMallePrincipalExtensionInputR30.Input C)
    (hSerre : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
      C.SerreLatticeIndependenceInput)
    (hMember : Even f → G2PlusPrincipalBlockAvailabilityInputR30.Input sigma f
      (Nat.mul_pos (by decide) hf) chi)
    (hRee : ∀ b : ℕ, 0 < b → Odd b → b ∣ 2 * f →
      Nat.card (fixed sigma b) = (3 ^ b) ^ 3 * (3 ^ b - 1) * ((3 ^ b) ^ 3 + 1))
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization ⊤,
      P.pair.alpha.field = if Even f then ⊥ else cyclotomicField 3 := by
  classical
  rcases Nat.even_or_odd f with heven | hodd
  · obtain ⟨P, hP⟩ :=
      G2PlusOriginalEvenConclusionR30.exists_original_even_matched
        sigma f hf A chi hrat hinv hcard (hBrauer _) hDM hSerre (hMember heven)
        heven hRee (fun b => hBrauer _) (hBrauer _)
    exact ⟨P, by simpa only [if_pos heven] using hP⟩
  · obtain ⟨P, hP⟩ :=
      G2PlusOriginalOddConclusionR29.exists_original_odd_matched
        sigma f hf A recognition chi hodd hrat hinv hOdd hcard
        (hBrauer _) (hBrauer _) (hBrauer _)
    exact ⟨P, by simpa only [if_neg (Nat.not_even_iff_odd.mpr hodd)] using hP⟩

end Feit.G2PlusAllParityR43
