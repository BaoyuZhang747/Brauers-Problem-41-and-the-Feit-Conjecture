import Feit.TrialityUnipotentOriginalAllR44

/-! The raw common antecedents of the retained eight-character construction.
The prescribed chi is fixed before either characteristic case is chosen.
Positive/negative cusp inputs remain the original raw inputs. No Witness,
matched pair, source condition or all-character factory is a record field. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityUnipotentRawContextR54
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityUnipotentNormCarrierR32 TrialityPrincipalOriginalSourceR44
open TrialityPositiveOriginalRawR44 TrialityNegativeOriginalRawR44
open TrialityUnipotentOriginalAllR44

variable {A W Q K : Type*} [Group A]
  (F sigma gamma : A →* A) (f : ℕ)
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  [(U.subgroupOf P).Normal]
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))

/-- The exact principal-series and common geometric antecedents. -/
structure Context where
  D : CosetMinimumSource W Q
  hF : ∀ x, F x = gamma (sigma^[f] x)
  hcomm : Function.Commute F sigma
  hbij : Function.Bijective sigma
  lift : W → A
  hprime : ∀ w, sigma (lift w) = lift w
  hgraph : ∀ w, gamma (lift w) = lift (D.graphW w)
  hLP : L ≤ P
  hUP : U ≤ P
  hdis : L ⊓ U = ⊥
  hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u
  hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P
  hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L
  hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U
  dimension : K → ℕ
  rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ)
  I : K → Type*
  BIdx : K → Type*
  relativeCoset : ∀ k, I k → Q
  hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i
  source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed
  k : K
  hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij))
  hBH : ∀ H : Subgroup
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)),
    BrauerRealisationInput H
  hdim : dimension k = 1
  hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ)
  principalSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F))
  principalLabels : Fin 6 ≃ principalSeries
  hfield : ∀ i, (principalLabels i).val.field = ⊥
  hHC : ∀ i, Feit.characterInnerProduct
    (Representation.ind P.subtype (inflate P L U hLP hUP hdis hfactor (rho k))).character
      ((principalLabels i).val : SkewFixedPoints.fixedSubgroup F → ℂ) =
        (principalMultiplicity i : ℂ)
  recognition : G2OriginalIsolatedOddR29.FieldRecognition
    (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) (3 * f)
  unipotentSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F))
  labels : (Fin 6 ⊕ Fin 2) ≃ unipotentSeries
  principal_agrees : ∀ i, (principalLabels i).val = (labels (Sum.inl i)).val
  hchi : chi ∈ unipotentSeries
  hC : C ≤ cyclotomicClosure
  hI : Complex.I ∈ C

variable (D : Context (W := W) (Q := Q) (K := K) F sigma gamma f P L U C chi)

/-- Odd-characteristic application of the retained same-label construction. -/
theorem odd_matched (p : ℕ)
    (F0 k0 L0 : Type*) [Field F0] [Fintype F0] [Field k0] [Finite k0]
    [Algebra F0 k0] [Algebra.IsAlgebraic F0 k0]
    [Field L0] [Algebra F0 L0] [Algebra.IsAlgebraic F0 L0] [IsAlgClosed L0]
    (positive : PositiveOddRaw
      (CommutingFixedRestrictionR12.automorphism F sigma D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 0)).val p F0 k0)
    (negative : NegativeOddRaw
      (CommutingFixedRestrictionR12.automorphism F sigma D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 1)).val p F0 k0 L0) :
    Nonempty (CyclotomicMatchedPairRealization
      (SkewFixedPoints.fixedSubgroup F) chi.realization (characterStabilizer chi)) := by
  obtain ⟨V⟩ := original_odd_all_eight
    D.D F sigma gamma f D.hF D.hcomm D.hbij D.lift D.hprime D.hgraph
    P L U D.hLP D.hUP D.hdis D.hfactor D.hP D.hL D.hU
    D.dimension D.rho D.I D.BIdx D.relativeCoset D.hfixed D.source D.k
    D.hAmbient D.hBH D.hdim D.hrho D.principalSeries D.principalLabels
    D.hfield D.hHC D.recognition D.unipotentSeries D.labels D.principal_agrees
    chi D.hchi C D.hC D.hI p F0 k0 L0 positive negative
  exact ⟨V.realization⟩

/-- Characteristic-two application of the same retained original labels. -/
theorem even_matched (F0 k0 : Type*)
    [Field F0] [Fintype F0] [Field k0] [Finite k0]
    [Algebra F0 k0] [CharP k0 2]
    (positive : PositiveEvenRaw
      (CommutingFixedRestrictionR12.automorphism F sigma D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 0)).val 2 F0 k0)
    (negative : NegativeEvenRaw
      (CommutingFixedRestrictionR12.automorphism F sigma D.hcomm D.hbij)
      f C D.hC D.hI (D.labels (Sum.inr 1)).val F0 k0) :
    Nonempty (CyclotomicMatchedPairRealization
      (SkewFixedPoints.fixedSubgroup F) chi.realization (characterStabilizer chi)) := by
  obtain ⟨V⟩ := original_even_all_eight
    D.D F sigma gamma f D.hF D.hcomm D.hbij D.lift D.hprime D.hgraph
    P L U D.hLP D.hUP D.hdis D.hfactor D.hP D.hL D.hU
    D.dimension D.rho D.I D.BIdx D.relativeCoset D.hfixed D.source D.k
    D.hAmbient D.hBH D.hdim D.hrho D.principalSeries D.principalLabels
    D.hfield D.hHC D.recognition D.unipotentSeries D.labels D.principal_agrees
    chi D.hchi C D.hC D.hI F0 k0 positive negative
  exact ⟨V.realization⟩

end Feit.TrialityUnipotentRawContextR54
