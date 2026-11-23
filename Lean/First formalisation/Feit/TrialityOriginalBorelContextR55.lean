import Feit.TrialityFixedBorelGeometryR55
import Feit.TrialityUnipotentRawContextR54

/-! Original HC context on the literal fixed Borel, torus and radical.
All seven finite geometry fields and radical normality are constructed
from the same ambient stable B=T U. The remaining HC/character/cohomology
interpretation is explicit; no original Context or matched conclusion is
an input. The ambient algebraic Borel interpretation remains internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalBorelContextR55
open Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityUnipotentNormCarrierR32 TrialityPrincipalOriginalSourceR44
open TrialityUnipotentRawContextR54 TrialityFixedBorelGeometryR55

variable {A : Type*} [Group A]

/-- Only the original ambient Borel geometry, before taking F-fixed points. -/
structure AmbientGeometry (F sigma : A →* A) where
  B : Subgroup A
  T : Subgroup A
  U : Subgroup A
  hTB : T ≤ B
  hUB : U ≤ B
  hdis : T ⊓ U = ⊥
  hfactor : ∀ b : B, ∃ t : T, ∃ u : U, (b : A) = t * u
  normal : (U.subgroupOf B).Normal
  hFB : ∀ x ∈ B, F x ∈ B
  hFT : ∀ x ∈ T, F x ∈ T
  hFU : ∀ x ∈ U, F x ∈ U
  hB : ∀ x, sigma x ∈ B ↔ x ∈ B
  hT : ∀ x, sigma x ∈ T ↔ x ∈ T
  hU : ∀ x, sigma x ∈ U ↔ x ∈ U

attribute [instance] AmbientGeometry.normal

variable (F sigma gamma : A →* A) (f : ℕ)
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (g : AmbientGeometry F sigma)

instance fixedRadicalNormal :
    ((fixedPart F g.U).subgroupOf (fixedPart F g.B)).Normal :=
  fixedPart_normal F g.B g.U

local notation "P" => fixedPart F g.B
local notation "L" => fixedPart F g.T
local notation "U" => fixedPart F g.U
local notation "hLP" => fixedPart_le F g.hTB
local notation "hUP" => fixedPart_le F g.hUB
local notation "hdis" => fixedPart_disjoint F g.T g.U g.hdis
local notation "hfactor" => fixed_factor F g.B g.T g.U g.hTB g.hUB g.hdis
  g.hfactor g.hFB g.hFT g.hFU

variable {W Q K : Type*}
  (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))

/-- The unchanged non-geometric source on exactly the derived fixed groups. -/
structure RawInput where
  D : CosetMinimumSource W Q
  hF : ∀ x, F x = gamma (sigma^[f] x)
  hcomm : Function.Commute F sigma
  hbij : Function.Bijective sigma
  lift : W → A
  hprime : ∀ w, sigma (lift w) = lift w
  hgraph : ∀ w, gamma (lift w) = lift (D.graphW w)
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
    (Representation.ind (P).subtype (inflate P L U hLP hUP hdis hfactor (rho k))).character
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

variable (D : RawInput (W := W) (Q := Q) (K := K) F sigma gamma f g C chi)

/-- Construct the original Context; no finite geometry law is a raw field. -/
def original_context :
    Context (W := W) (Q := Q) (K := K) F sigma gamma f P L U C chi where
  D := D.D
  hF := D.hF
  hcomm := D.hcomm
  hbij := D.hbij
  lift := D.lift
  hprime := D.hprime
  hgraph := D.hgraph
  «hLP» := hLP
  «hUP» := hUP
  «hdis» := hdis
  «hfactor» := hfactor
  hP := fixedPart_stable F sigma D.hcomm D.hbij g.B g.hB
  hL := fixedPart_stable F sigma D.hcomm D.hbij g.T g.hT
  hU := fixedPart_stable F sigma D.hcomm D.hbij g.U g.hU
  dimension := D.dimension
  rho := D.rho
  I := D.I
  BIdx := D.BIdx
  relativeCoset := D.relativeCoset
  hfixed := D.hfixed
  source := D.source
  k := D.k
  hAmbient := D.hAmbient
  hBH := D.hBH
  hdim := D.hdim
  hrho := D.hrho
  principalSeries := D.principalSeries
  principalLabels := D.principalLabels
  hfield := D.hfield
  hHC := D.hHC
  recognition := D.recognition
  unipotentSeries := D.unipotentSeries
  labels := D.labels
  principal_agrees := D.principal_agrees
  hchi := D.hchi
  hC := D.hC
  hI := D.hI

end Feit.TrialityOriginalBorelContextR55
