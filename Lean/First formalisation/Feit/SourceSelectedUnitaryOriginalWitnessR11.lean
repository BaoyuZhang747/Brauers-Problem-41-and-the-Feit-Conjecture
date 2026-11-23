import Feit.SourceSelectedPairedReturnR10
import Feit.TypeAOrderedNativeOriginalCoordinateR11

/-! One named witness of the already proved SAME selected return theorem.
The six choices are dependent choices from that ONE proof, and all its
properties remain attached. The actual original map and coordinate proof
use those identical constants. Inferred Prop definitions require DIRECT
proof and full actual type gates; no new source premise is introduced. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceSelectedUnitaryOriginalWitnessR11
open TypeAPrimeGraphWrapChartsR9
open TypeAOriginalOrderedFrameSquareR10 TypeAOrderedFrameReturnR10
open TypeATorusForwardConjugationR8 TypeAFramePolynomialConjugationR9

namespace Unitary

open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
variable [Algebra (ZMod p) K]
variable (f : ℕ) (hq : Nat.card F=p^f)
open SourceUnitaryFixedReindexR6

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (chi : Irr (standardSU F K hquad n))
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "r0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)
variable (k : ℕ)
variable (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : Ext)
local notation "t" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : Ext)

local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t

local notation "Q" => (SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))

local notation "r" => Nat.card Q


local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "J" => (unitEmbedding e.toRingHom).comp (standardGU F K hquad n).subtype

local notation "E" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
local notation "D0" => ClassicalBlockConcreteDatumR7.blockDatum F L n hn E true WF
  (SourceReferenceTorusFullFFibersR9.Unitary.standardIndex_fibers F L d n lam z hgraph)

variable (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))
  (x : (SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) ((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))))) (l : (SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph))) (b : Bool) (hx : x.val=(StandardUnitaryRegularExtensionR8.regular F K hquad n p) l.val*((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))^(if b then 1 else 0)*((SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : (StandardUnitaryRegularExtensionR8.Extension F K hquad n p)))^((Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))/(Nat.card ((SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))))))

include hq hKL hPerfect hSimple hn3 hgraphE in
def selected_return :=
  SourceSelectedPairedReturnR10.Unitary.exists_selected_paired_return
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
    (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
    (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx

local notation "SR" => selected_return
  (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
  (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx
local notation "S1" => Classical.choose_spec SR
local notation "S2" => Classical.choose_spec S1
local notation "S3" => Classical.choose_spec S2
local notation "S4" => Classical.choose_spec S3
local notation "S5" => Classical.choose_spec S4
local notation "HS" => Classical.choose SR
local notation "CS" => Classical.choose S1
local notation "VS" => Classical.choose S2
local notation "MS" => Classical.choose S3
local notation "POS" => Classical.choose S4
local notation "DS" => Classical.choose S5
local notation "FACTS" => Classical.choose_spec S5

def frames := HS
def matrices := CS
def factorPermutation := VS
def cycleLength := MS
def positive_step := POS
def pairedDatum := DS
def selection_properties := FACTS

local notation "DEG" => FACTS.2.1
local notation "H0" => FACTS.2.2.1
local notation "CZERO" => FACTS.2.2.2.1
local notation "CH" => FACTS.2.2.2.2.1
local notation "STEP" => FACTS.2.2.2.2.2.2.1
local notation "WRAP" => FACTS.2.2.2.2.2.2.2.1
local notation "DATA" => FACTS.2.2.2.2.2.2.2.2.1

def frame_zero := congrArg Subtype.val H0

theorem internal_matrix (j : ℕ) :
    J x.val.left*matrixAction L (iterateFrobeniusEquiv L p (f/r)) b (C0*(HS j).val)=
      C0*(HS (j+1)).val*permutationUnit L VS := by
  simpa only [CH] using STEP j

theorem wrap_matrix : C0⁻¹*wrapInner (Fin n) L p (f/r) (MS+1) b true (J x.val.left)*
    matrixAction L (iterateFrobeniusEquiv L p (f/r)) (wrapGraph (MS+1) b true) (C0*(HS MS).val)=
      permutationUnit L (E*(VS^MS)⁻¹) := by
  simpa only [CZERO,CH] using WRAP

local notation "HZ" => frame_zero
  (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
  (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx
local notation "HSTEP" => internal_matrix
  (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
  (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx
local notation "HWRAP" => wrap_matrix
  (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
  (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx

def originalEquiv :=
  (TypeAOrderedNativeSkewFixedR10.fixedEquiv L p MS n hn (f/r) POS b true VS E WF C0
    (J x.val.left) (fun j=>(HS j).val) HZ HSTEP HWRAP (PairedCyclicProductToralDomainR9.PairedWordDatum.raw DS) DATA).trans
    (TypeAOriginalSkewCoordinatesR10.Unitary.originalEquiv L p MS (f/r) b F K hquad e n f hq
      (J x.val.left) DEG)

def mapped_coordinate (g : PairedCyclicProductToralDomainR9.rationalGroup L p (PairedCyclicProductToralDomainR9.PairedWordDatum.raw DS) false) :=
  TypeAOrderedNativeOriginalCoordinateR11.Unitary.mapped_coordinate F L p MS n hn (f/r) POS b
    VS E WF C0 (J x.val.left) (fun j=>(HS j).val) HZ HSTEP (PairedCyclicProductToralDomainR9.PairedWordDatum.raw DS) f hq DEG K hquad e HWRAP DATA g

end Unitary
end Feit.SourceSelectedUnitaryOriginalWitnessR11
