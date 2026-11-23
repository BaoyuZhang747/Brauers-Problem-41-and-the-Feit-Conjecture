import Feit.TrialityPrincipalFixedUpperR33
import Feit.EvenSymplecticC4LowerR33
import Feit.TrialityC4MatchedPairR33
import Feit.G2OriginalIsolatedOddR29
import Feit.TrialityUnipotentConclusionR33
import Feit.FieldPrimeCyclicTwelveMatricesR32

/-! The original characteristic-two twisted-D principal branch. The actual
positive field generator has period 2f on the SAME F=gamma*sigma^f fixed group.
The pinned F2 subsystem and its ordered simple-root product give the C4
element. One native rational upper is retained through the positive lower
construction and the matched-pair output. The original source attachment
identifies all ten twisted-D4 unipotents as principal; no enumeration or
desired extension is assumed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.SourceTwistedDPrincipalR36
open Matrix Representation CyclicAutomorphismAmbient
open scoped MatrixGroups
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityUnipotentNormCarrierR32 FieldPrimeCyclicTwelveMatricesR32

/-- Preserve the manuscript's ordered root product, including its E13 entry. -/
theorem root_product_matrix :
    (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)) *
        !![1, 0, 0; 0, 1, 1; 0, 0, 1] =
      (charTwoUnipotent (1 : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [charTwoUnipotent, Matrix.mul_fin_three]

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
theorem exists_original_principal
    (hdim : dimension k = 1)
    (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
    (chi : Irr S) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition (phi) (2 * f))
    (iota : SL(3, ZMod 2) →* S) (hiota : Function.Injective iota)
    (hprimeField : ∀ M, (phi) (iota M) = iota M) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  let u : S := iota (charTwoUnipotent (1 : ZMod 2))
  have hu : orderOf u = 4 :=
    (orderOf_injective iota hiota _).trans (charTwo_order (1 : ZMod 2))
  have hfu : (phi) u = u := hprimeField _
  obtain ⟨Xhat, hX, hinvAll, hcoeff⟩ :=
    TrialityPrincipalFixedUpperR33.exists_fixed_upper
      D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor
      hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient
      hdim hrho chi hchi hocc
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (phi)) := by
    rw [G2OriginalIsolatedOddR29.action_eq (phi) (2 * f) recognition]
    exact recognition.equivalence.injective
  obtain ⟨lowerData⟩ := EvenSymplecticC4LowerR33.positive
    (phi) u hu hfu (2 * f) recognition.order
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
    ((G2OriginalIsolatedOddR29.action_image (phi) (2 * f) recognition).trans
      (G2OriginalIsolatedOddR29.stabilizer_eq_top (phi) (2 * f) recognition chi hinv).symm)⟩

end Feit.SourceTwistedDPrincipalR36
