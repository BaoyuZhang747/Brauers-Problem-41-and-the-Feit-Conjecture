import Feit.TrialityOriginalBorelContextR55
import Feit.TrialityLiteralToralSourceR55
import Feit.TrialityUnipotentOccurrenceAllR55

/-! Literal fixed Borel, singleton trivial torus source and actual occurrence.
Seven finite geometric laws and source irreducibility are derived. The
ordered multiplicity vector is absent; only same-label actual occurrences
are used. Full support, actual algebraic model and cusp cohomology remain
precise explicit inputs on the same original group and character. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityLiteralBorelOccurrenceR55
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityUnipotentNormCarrierR32
open TrialityOriginalBorelContextR55 (AmbientGeometry)
open TrialityFixedBorelGeometryR55
open TrialityPositiveOriginalRawR44 TrialityNegativeOriginalRawR44

variable {A W Q : Type*} [Group A]
  (F sigma gamma : A →* A) (f : ℕ)
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (g : AmbientGeometry F sigma)
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))

local notation "P" => fixedPart F g.B
local notation "L" => fixedPart F g.T
local notation "U" => fixedPart F g.U
local notation "hLP" => fixedPart_le F g.hTB
local notation "hUP" => fixedPart_le F g.hUB
local notation "hdis" => fixedPart_disjoint F g.T g.U g.hdis
local notation "hfactor" => fixed_factor F g.B g.T g.U g.hTB g.hUB g.hdis
  g.hfactor g.hFB g.hFT g.hFU

/-- Original same-label data, with literal singleton toral source and occurrence. -/
structure RawInput where
  D : CosetMinimumSource W Q
  hF : ∀ x, F x = gamma (sigma^[f] x)
  hcomm : Function.Commute F sigma
  hbij : Function.Bijective sigma
  lift : W → A
  hprime : ∀ w, sigma (lift w) = lift w
  hgraph : ∀ w, gamma (lift w) = lift (D.graphW w)
  I : Type*
  BIdx : Type*
  relativeCoset : I → Q
  hfixed : ∀ i, D.graphQ (relativeCoset i) = relativeCoset i
  support : SupportPresentation (BIdx := BIdx) P
    (inflate P L U hLP hUP hdis hfactor (TrialityLiteralToralSourceR55.rho L PUnit.unit.{1}))
    (fun i : I => representative D F sigma gamma f hF lift hprime hgraph
      (relativeCoset i) (hfixed i))
  hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij))
  hBH : ∀ H : Subgroup
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)),
    BrauerRealisationInput H
  principalSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F))
  principalLabels : Fin 6 ≃ principalSeries
  hfield : ∀ i, (principalLabels i).val.field = ⊥
  hocc : ∀ i, Feit.characterInnerProduct
    (Representation.ind (P).subtype (inflate P L U hLP hUP hdis hfactor (TrialityLiteralToralSourceR55.rho L PUnit.unit.{1}))).character
      ((principalLabels i).val : SkewFixedPoints.fixedSubgroup F → ℂ) ≠ 0
  recognition : G2OriginalIsolatedOddR29.FieldRecognition
    (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) (3 * f)
  unipotentSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F))
  labels : (Fin 6 ⊕ Fin 2) ≃ unipotentSeries
  principal_agrees : ∀ i, (principalLabels i).val = (labels (Sum.inl i)).val
  hchi : chi ∈ unipotentSeries
  hC : C ≤ cyclotomicClosure
  hI : Complex.I ∈ C

variable (D : RawInput (W := W) (Q := Q) F sigma gamma f g C chi)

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
  let supp := TrialityLiteralToralSourceR55.singletonSupport
    D.D F sigma gamma f D.hF D.lift D.hprime D.hgraph
    P L U hLP hUP hdis hfactor D.relativeCoset D.hfixed D.support
  obtain ⟨V⟩ := TrialityUnipotentOccurrenceAllR55.original_odd_all_eight
    D.D F sigma gamma f D.hF D.hcomm D.hbij D.lift D.hprime D.hgraph
    P L U hLP hUP hdis hfactor
    (fixedPart_stable F sigma D.hcomm D.hbij g.B g.hB)
    (fixedPart_stable F sigma D.hcomm D.hbij g.T g.hT)
    (fixedPart_stable F sigma D.hcomm D.hbij g.U g.hU)
    TrialityLiteralToralSourceR55.dimension (TrialityLiteralToralSourceR55.rho L)
    (fun _ : PUnit.{1} => D.I) (fun _ : PUnit.{1} => D.BIdx)
    (fun _ : PUnit.{1} => D.relativeCoset) (fun _ : PUnit.{1} => D.hfixed) supp PUnit.unit.{1}
    D.hAmbient D.hBH rfl rfl D.principalSeries D.principalLabels
    D.hfield D.hocc D.recognition D.unipotentSeries D.labels D.principal_agrees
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
  let supp := TrialityLiteralToralSourceR55.singletonSupport
    D.D F sigma gamma f D.hF D.lift D.hprime D.hgraph
    P L U hLP hUP hdis hfactor D.relativeCoset D.hfixed D.support
  obtain ⟨V⟩ := TrialityUnipotentOccurrenceAllR55.original_even_all_eight
    D.D F sigma gamma f D.hF D.hcomm D.hbij D.lift D.hprime D.hgraph
    P L U hLP hUP hdis hfactor
    (fixedPart_stable F sigma D.hcomm D.hbij g.B g.hB)
    (fixedPart_stable F sigma D.hcomm D.hbij g.T g.hT)
    (fixedPart_stable F sigma D.hcomm D.hbij g.U g.hU)
    TrialityLiteralToralSourceR55.dimension (TrialityLiteralToralSourceR55.rho L)
    (fun _ : PUnit.{1} => D.I) (fun _ : PUnit.{1} => D.BIdx)
    (fun _ : PUnit.{1} => D.relativeCoset) (fun _ : PUnit.{1} => D.hfixed) supp PUnit.unit.{1}
    D.hAmbient D.hBH rfl rfl D.principalSeries D.principalLabels
    D.hfield D.hocc D.recognition D.unipotentSeries D.labels D.principal_agrees
    chi D.hchi C D.hC D.hI F0 k0 positive negative
  exact ⟨V.realization⟩

end Feit.TrialityLiteralBorelOccurrenceR55
