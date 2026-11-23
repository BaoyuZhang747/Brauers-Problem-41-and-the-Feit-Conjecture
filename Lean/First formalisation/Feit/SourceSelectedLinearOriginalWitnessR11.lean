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
namespace Feit.SourceSelectedLinearOriginalWitnessR11
open TypeAPrimeGraphWrapChartsR9
open TypeAOriginalOrderedFrameSquareR10 TypeAOrderedFrameReturnR10
open TypeATorusForwardConjugationR8 TypeAFramePolynomialConjugationR9

namespace Linear

open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
open SourceLinearFixedReindexR6

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "E0" => StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi
local notation "r0" => Nat.card E0
variable (k : ℕ)
variable (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : Ext)
local notation "t" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : Ext)

local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t

local notation "Q" => (SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))

local notation "r" => Nat.card Q



local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "J" => unitEmbedding (algebraMap F L)

local notation "E" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam
local notation "D0" => ClassicalBlockConcreteDatumR7.blockDatum F L n hn E false WF
  (SourceReferenceTorusFullFFibersR9.Linear.standardIndex_fibers F L d n lam z hgraph)

variable (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi))
  (x : (SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) p chi ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : (StandardLinearRegularExtensionR8.Extension F n p))) ((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : (StandardLinearRegularExtensionR8.Extension F n p))))) (l : (SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph))) (b : Bool) (hx : x.val=(StandardLinearRegularExtensionR8.regular F n p) l.val*((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : (StandardLinearRegularExtensionR8.Extension F n p)))^(if b then 1 else 0)*((SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : (StandardLinearRegularExtensionR8.Extension F n p)))^((Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi))/(Nat.card ((SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))))))

include hq in
def selected_return :=
  SourceSelectedPairedReturnR10.Linear.exists_selected_paired_return
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
    (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
    (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx

local notation "SR" => selected_return
  (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
  (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx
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

theorem wrap_matrix : C0⁻¹*wrapInner (Fin n) L p (f/r) (MS+1) b false (J x.val.left)*
    matrixAction L (iterateFrobeniusEquiv L p (f/r)) (wrapGraph (MS+1) b false) (C0*(HS MS).val)=
      permutationUnit L (E*(VS^MS)⁻¹) := by
  simpa only [CZERO,CH] using WRAP

local notation "HZ" => frame_zero
  (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
  (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx
local notation "HSTEP" => internal_matrix
  (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
  (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx
local notation "HWRAP" => wrap_matrix
  (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
  (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
  (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx

def originalEquiv :=
  (TypeAOrderedNativeSkewFixedR10.fixedEquiv L p MS n hn (f/r) POS b false VS E WF C0
    (J x.val.left) (fun j=>(HS j).val) HZ HSTEP HWRAP (PairedCyclicProductToralDomainR9.PairedWordDatum.raw DS) DATA).trans
    (TypeAOriginalSkewCoordinatesR10.Linear.originalEquiv L p MS (f/r) b F n f hq
      (J x.val.left) DEG)

def mapped_coordinate (g : PairedCyclicProductToralDomainR9.rationalGroup L p (PairedCyclicProductToralDomainR9.PairedWordDatum.raw DS) false) :=
  TypeAOrderedNativeOriginalCoordinateR11.Linear.mapped_coordinate F L p MS n hn (f/r) POS b
    VS E WF C0 (J x.val.left) (fun j=>(HS j).val) HZ HSTEP (PairedCyclicProductToralDomainR9.PairedWordDatum.raw DS) f hq DEG HWRAP DATA g

end Linear
end Feit.SourceSelectedLinearOriginalWitnessR11
