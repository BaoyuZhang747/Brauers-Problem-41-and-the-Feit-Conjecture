import Feit.F4RationalCuspidalGlobalR31
import Feit.F4RationalCuspidalLowerR31
import Feit.F4OriginalCoxeterMatchedR30

/-! The original rational-cuspidal matching after the local joining deduction.
The positive rows reuse the fixed C8 construction with pure outer generator;
the negative row uses the literal z^4 Lang construction and the SAME root.
JoinedLocalReturns is an internal obligation, never a cited background input. -/
noncomputable section
namespace Feit.F4RationalCuspidalMatchedR31
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient CoxeterGalleryRegularGlobalR30
open F4CoxeterCoefficientRowsR30 F4CoxeterCyclicLowerR30
open F4OriginalCoxeterLowerR30 F4OriginalCoxeterMatchedR30

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
  (z : fixed sigma 1) (hz : orderOf z = 8)
  (chi : Irr (fixed sigma (2 * f))) (hchi : chi.field = ⊥)
  (hinv : ∀ g : fixed sigma (2 * f), chi (automorphism sigma (2 * f) hr g) = chi g)

local notation "phi" => automorphism sigma (2 * f) hr
local notation "K" => cyclotomicField 8
local notation "hK" => cyclotomicField_le_closure (by decide : 0 < 8)

include A hz hchi hinv in
theorem positive_matched
    (models : F4RationalCuspidalGlobalR31.Models
      (sigma := sigma) (hr := hr) 1)
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hjoined : F4RationalCuspidalGlobalR31.JoinedLocalReturns
      (sigma := sigma) (hr := hr) 1 chi models hBA) :
    Conclusion sigma f hr chi := by
  obtain ⟨Z, hZn, hreturns⟩ := F4RationalCuspidalGlobalR31.exists_original_returns
    (sigma := sigma) (hr := hr) 1 chi models hBA A.order hchi hinv
    (Or.inl (by simp)) hjoined
  let L0 := F4OriginalFixedEightR30.lower sigma z
  let hL0 := F4OriginalFixedEightR30.lower_fixed sigma z
  letI := originalFinite sigma z 8 hz (by decide)
  have hcard : Nat.card L0 = 8 := original_card sigma z 8 hz
  obtain ⟨lambda, hb, _, Y, hY, hY1, _⟩ :=
    F4OriginalFixedEightR30.same_original_line sigma z (2 * f) hr A.order hz
  let ha := F4FixedCyclicLowerR29.trivialLang sigma (2 * f)
  let H := carrier sigma f hr L0 hL0 1 1 ha
  refine ⟨character_zpowers_invariant phi chi hinv, H, ?_⟩
  apply F4CoxeterMatchedPairR30.matched_of_same_upper
    sigma f hr L0 hL0 1 1 ha A chi Z hZn lambda hb 1 Y hY hY1
    (by rw [hcard]; decide) hBA (hBH H)
  intro tau hfix
  have hfixK : FixesFieldInCyclotomicClosure K tau := by
    simpa only [hcard] using hfix
  let t : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
      ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
  exact hreturns t

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem negative_matched
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma0 : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma0)
    (f0 : ℕ) (hr0 : 0 < 2 * f0) [Fintype (fixed (pointEnd L sigma0) (2 * f0))]
    (A0 : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition
      (pointEnd L sigma0) f0 hr0)
    (z0 : fixed (pointEnd L sigma0) 1) (hz0 : orderOf z0 = 8)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f0) = -1)
    (chi0 : Irr (fixed (pointEnd L sigma0) (2 * f0))) (hchi0 : chi0.field = ⊥)
    (hinv0 : ∀ g : fixed (pointEnd L sigma0) (2 * f0),
      chi0 (automorphism (pointEnd L sigma0) (2 * f0) hr0 g) = chi0 g)
    (models : F4RationalCuspidalGlobalR31.Models
      (sigma := pointEnd L sigma0) (hr := hr0) alpha)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma0) (2 * f0) hr0)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma0) (2 * f0) hr0)),
      BrauerRealisationInput H)
    (hjoined : F4RationalCuspidalGlobalR31.JoinedLocalReturns
      (sigma := pointEnd L sigma0) (hr := hr0) alpha chi0 models hBA) :
    Conclusion (pointEnd L sigma0) f0 hr0 chi0 := by
  obtain ⟨Z, hZn, hreturns⟩ := F4RationalCuspidalGlobalR31.exists_original_returns
    (sigma := pointEnd L sigma0) (hr := hr0) alpha chi0 models hBA
    A0.order hchi0 hinv0 (Or.inr halpha) hjoined
  let L0 := F4OriginalFixedEightR30.lower (pointEnd L sigma0) z0
  let hL0 := F4OriginalFixedEightR30.lower_fixed (pointEnd L sigma0) z0
  letI := originalFinite (pointEnd L sigma0) z0 8 hz0 (by decide)
  have hcard : Nat.card L0 = 8 := original_card (pointEnd L sigma0) z0 8 hz0
  obtain ⟨lambda, hb, _, n, _, _, a, ha, Y, hY, hYalpha, _, _, _⟩ :=
    F4RationalCuspidalLowerR31.exists_original_minus_lower F L G sigma0
      hLang hDomain f0 hr0 A0 z0 hz0 alpha halpha
  let H := carrier (pointEnd L sigma0) f0 hr0 L0 hL0 n a ha
  refine ⟨character_zpowers_invariant _ chi0 hinv0, H, ?_⟩
  apply F4CoxeterMatchedPairR30.matched_of_same_upper
    (pointEnd L sigma0) f0 hr0 L0 hL0 n a ha A0 chi0 Z hZn lambda hb alpha Y hY hYalpha
    (by rw [hcard]; decide) hBA (hBH H)
  intro tau hfix
  have hfixK : FixesFieldInCyclotomicClosure K tau := by
    simpa only [hcard] using hfix
  let t : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
      ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
  exact hreturns t

end Feit.F4RationalCuspidalMatchedR31
