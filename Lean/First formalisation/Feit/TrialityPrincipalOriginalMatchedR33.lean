import Feit.TrialityPrincipalFixedUpperR33
import Feit.TrialityC4MatchedPairR33
import Feit.G2OriginalIsolatedOddR29
import Feit.TrialityUnipotentConclusionR33
import Feit.TrialityUnipotentMatricesR33

/-! Original triality principal constituents, on the actual F-fixed group.
The original fixed-point equation retains f; the positive point Frobenius
has its full order 3f. A chosen native order-four fixed element supplies the
same C4 lower. The upper, trivial coefficient line, lower extension and
matched realization are deductions, never published-input predicates. -/
noncomputable section
namespace Feit.TrialityPrincipalOriginalMatchedR33
open Representation CyclicAutomorphismAmbient
open scoped MatrixGroups
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityUnipotentNormCarrierR32

variable {A W Q K : Type*} [Group A]
  (D : CosetMinimumSource W Q)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
  (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
  (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
  (dimension : K → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : K → Type*) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : K)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hBH : ∀ H : Subgroup
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)),
    BrauerRealisationInput H)

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)

include source hP hL hU hAmbient in
theorem exists_original_principal_matched
    (hdim : dimension k = 1)
    (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
    (chi : Irr S) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition (phi) (3 * f))
    (u : S) (hu : orderOf u = 4) (hfu : (phi) u = u) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  obtain ⟨Xhat, hX, hinvAll, hcoeff⟩ :=
    TrialityPrincipalFixedUpperR33.exists_fixed_upper
      D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
      hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient
      hdim hrho chi hchi hocc
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (phi)) := by
    rw [G2OriginalIsolatedOddR29.action_eq (phi) (3 * f) recognition]
    exact recognition.equivalence.injective
  obtain ⟨lowerData⟩ := TrialityUnipotentC4LineR32.positive_line
    (phi) u hu hfu f recognition.order
  obtain ⟨pair, hcard, hcyclic, hdegree, hinjective, hfield⟩ :=
    TrialityC4MatchedPairR33.matched_of_same_upper (phi) u 1 hu hfu
      (Commute.one_left u) hfaith (TrialityC4MatchedPairR33.positive_word_power (phi) u)
      1 lowerData chi Xhat hX hAmbient (hBH _)
      (by
        intro tau _
        refine ⟨1, ?_, ?_⟩
        · simpa only [MonoidHom.one_comp, Irr.twist_one] using hcoeff tau
        · simp [CyclotomicKummerCocycle.complexRatio, CyclotomicKummerCocycle.ratio])
  have hinv (g : S) : chi ((phi) g) = chi g := hinvAll (generatorAut (phi)) g
  exact ⟨TrialityUnipotentConclusionR33.ofPair
    (hBA := hAmbient) (hBH := hBH)
    (CyclicNormCarrier.carrier (lower (phi) u) (word (phi) 1)) pair
    hcard hcyclic hdegree hinjective hfield
    ((G2OriginalIsolatedOddR29.action_image (phi) (3 * f) recognition).trans
      (G2OriginalIsolatedOddR29.stabilizer_eq_top (phi) (3 * f) recognition chi hinv).symm)⟩

variable (hdim : dimension k = 1)
  (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
  (chi : Irr (SkewFixedPoints.fixedSubgroup F)) (hchi : chi.field = ⊥)
  (hocc : Feit.characterInnerProduct
    (Representation.ind P.subtype
      (inflate P L U hLP hUP hdis hfactor (rho k))).character
    (chi : SkewFixedPoints.fixedSubgroup F → ℂ) ≠ 0)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition
    (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) (3 * f))

include source hP hL hU hdim hrho hchi hocc recognition in
theorem original_odd_principal {k0 : Type*} [Field k0]
    (iota : SL(3, k0) →* S) (hiota : Function.Injective iota)
    (sigma0 : k0 ≃+* k0)
    (he : ∀ M, (phi) (iota M) = iota (Matrix.SpecialLinearGroup.map sigma0.toRingHom M))
    (hodd : (2 : k0) ≠ 0) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  obtain ⟨hu, hfu⟩ := TrialityUnipotentMatricesR33.original_odd iota hiota (phi) sigma0 he hodd
  exact exists_original_principal_matched
    D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
    hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient hBH
    hdim hrho chi hchi hocc recognition (iota TrialityUnipotentMatricesR33.oddMatrix) hu hfu

include source hP hL hU hdim hrho hchi hocc recognition in
theorem original_even_principal {k0 : Type*} [Field k0] [CharP k0 2]
    (iota : SL(3, k0) →* S) (hiota : Function.Injective iota)
    (sigma0 : k0 ≃+* k0)
    (he : ∀ M, (phi) (iota M) = iota (Matrix.SpecialLinearGroup.map sigma0.toRingHom M)) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  obtain ⟨hu, hfu, _⟩ := TrialityUnipotentMatricesR33.original_even iota hiota (phi) sigma0 he
  exact exists_original_principal_matched
    D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
    hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient hBH
    hdim hrho chi hchi hocc recognition
    (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k0))) hu hfu

end Feit.TrialityPrincipalOriginalMatchedR33
