import Feit.SourceSelectedPairedReturnR10
import Feit.TypeAOriginalOrderedSchemeComparisonR10

/-! WORK ONLY. One original selected mixed generator supplies the paired
datum, its actual zero-coordinate return, the all-algebra matrix square and
both original group-scheme squares. The concrete lower map uses the SAME
weight Levi with its original C0-conjugated inclusion. No separate frame
choice, source interpretation or compact-support invariance is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceSelectedPairedSchemeComparisonR10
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

include hq in
theorem exists_selected_paired_scheme_comparison (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    ∃ (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L)
      (C : ℕ → GeneralLinearGroup (Fin n) L) (v : Equiv.Perm (Fin n)) (m : ℕ)
      (hpositive : 0<f/r)
      (D : PairedCyclicProductToralDomainR9.PairedWordDatum L p m n),
      r=m+1 ∧ (f/r)*(m+1)=f ∧ H 0=1 ∧ C 0=C0 ∧
      (∀j, C j=C0*(H j).val) ∧
      (∀i j, WF (v i)=WF (v j) ↔ WF i=WF j) ∧
      (∀j, J x.val.left*matrixAction L (iterateFrobeniusEquiv L p (f/r)) b (C j)=
        C (j+1)*permutationUnit L v) ∧
      (C 0)⁻¹*wrapInner (Fin n) L p (f/r) (m+1) b false (J x.val.left)*
        matrixAction L (iterateFrobeniusEquiv L p (f/r)) (wrapGraph (m+1) b false) (C m)=
          permutationUnit L (E*(v^m)⁻¹) ∧
      D.raw.toMatrixData=TypeANormalizedPairedMatrixR10.matrixData L p m n hn
        (f/r) hpositive (TypeAOrderedFrameReturnR10.arrowGraph m b false)
        (TypeAOrderedFrameReturnR10.arrowPermutation m v E) (fun j=>(H j.val).val) WF ∧
      (∀j, D.reference.primalConjugator j=(H j.val).val) ∧
      (∀j, D.reference.dualConjugator j=1) ∧
      (∀j, D.reference.permutation j=TypeAOrderedFrameReturnR10.arrowPermutation m v E j) ∧
      (∀(A : Type) [CommRing A] [Algebra L A]
        (g : Fin (m+1) → GeneralLinearGroup (Fin n) A),
        (fun j=>GeneralLinearGroup.map (algebraMap L A)
            (targetInner m (Fin n) L (J x.val.left)
              (wrapInner (Fin n) L p (f/r) (m+1) b false (J x.val.left)) j)*
          matrixWord L (Fin n) p (f/r)
            (arrowGraph m b false (CycleFactorReversalR9.previous m j)) 1 A
            (GeneralLinearGroup.map (algebraMap L A) C0*
              g (CycleFactorReversalR9.previous m j)*
              (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹)*
          (GeneralLinearGroup.map (algebraMap L A)
            (targetInner m (Fin n) L (J x.val.left)
              (wrapInner (Fin n) L p (f/r) (m+1) b false (J x.val.left)) j))⁻¹)=
        (fun j=>GeneralLinearGroup.map (algebraMap L A) C0*
          PairedCyclicProductToralDomainR9.primalPolynomial L p D.raw.toMatrixData A g j*
          (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹)) ∧
      Nonempty (PairedCyclicProductToralDomainR9.ReturnIdentification L p F m D0 D.raw) ∧
      TypeAOriginalOrderedSchemeComparisonR10.Comparison m n L p (f/r) b false
        v E C0 (J x.val.left)
        (wrapInner (Fin n) L p (f/r) (m+1) b false (J x.val.left))
        (fun j=>(H j).val) WF := by
  obtain ⟨H,C,v,m,hpositive,D,hr,hdegree,hH0,hC0,hCH,hv,hstep,hwrap,hD,hprim,hdual,hperm,hsquare,hreturn⟩ :=
    SourceSelectedPairedReturnR10.Linear.exists_selected_paired_return
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
      (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx
  have hzero : (H 0).val=1 := congrArg Subtype.val hH0
  have hs : ∀j, J x.val.left*matrixAction L (iterateFrobeniusEquiv L p (f/r)) b
      (C0*(H j).val)=C0*(H (j+1)).val*permutationUnit L v := by
    simpa only [hCH] using hstep
  have hw : C0⁻¹*wrapInner (Fin n) L p (f/r) (m+1) b false (J x.val.left)*
      matrixAction L (iterateFrobeniusEquiv L p (f/r)) (wrapGraph (m+1) b false)
        (C0*(H m).val)=permutationUnit L (E*(v^m)⁻¹) := by
    simpa only [hC0,hCH] using hwrap
  have hcomparison := TypeAOriginalOrderedSchemeComparisonR10.comparison m n L p (f/r)
    b false v E C0 (J x.val.left)
    (wrapInner (Fin n) L p (f/r) (m+1) b false (J x.val.left))
    (fun j=>(H j).val) WF hzero hs hw hv
    (SourceReferenceTorusFullFFibersR9.Linear.standardIndex_fibers F L d n lam z hgraph)
    (fun j=>(H j).property)
  exact ⟨H,C,v,m,hpositive,D,hr,hdegree,hH0,hC0,hCH,hv,hstep,hwrap,hD,hprim,hdual,hperm,hsquare,hreturn,hcomparison⟩

end Linear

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

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_selected_paired_scheme_comparison (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    ∃ (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L)
      (C : ℕ → GeneralLinearGroup (Fin n) L) (v : Equiv.Perm (Fin n)) (m : ℕ)
      (hpositive : 0<f/r)
      (D : PairedCyclicProductToralDomainR9.PairedWordDatum L p m n),
      r=m+1 ∧ (f/r)*(m+1)=f ∧ H 0=1 ∧ C 0=C0 ∧
      (∀j, C j=C0*(H j).val) ∧
      (∀i j, WF (v i)=WF (v j) ↔ WF i=WF j) ∧
      (∀j, J x.val.left*matrixAction L (iterateFrobeniusEquiv L p (f/r)) b (C j)=
        C (j+1)*permutationUnit L v) ∧
      (C 0)⁻¹*wrapInner (Fin n) L p (f/r) (m+1) b true (J x.val.left)*
        matrixAction L (iterateFrobeniusEquiv L p (f/r)) (wrapGraph (m+1) b true) (C m)=
          permutationUnit L (E*(v^m)⁻¹) ∧
      D.raw.toMatrixData=TypeANormalizedPairedMatrixR10.matrixData L p m n hn
        (f/r) hpositive (TypeAOrderedFrameReturnR10.arrowGraph m b true)
        (TypeAOrderedFrameReturnR10.arrowPermutation m v E) (fun j=>(H j.val).val) WF ∧
      (∀j, D.reference.primalConjugator j=(H j.val).val) ∧
      (∀j, D.reference.dualConjugator j=1) ∧
      (∀j, D.reference.permutation j=TypeAOrderedFrameReturnR10.arrowPermutation m v E j) ∧
      (∀(A : Type) [CommRing A] [Algebra L A]
        (g : Fin (m+1) → GeneralLinearGroup (Fin n) A),
        (fun j=>GeneralLinearGroup.map (algebraMap L A)
            (targetInner m (Fin n) L (J x.val.left)
              (wrapInner (Fin n) L p (f/r) (m+1) b true (J x.val.left)) j)*
          matrixWord L (Fin n) p (f/r)
            (arrowGraph m b true (CycleFactorReversalR9.previous m j)) 1 A
            (GeneralLinearGroup.map (algebraMap L A) C0*
              g (CycleFactorReversalR9.previous m j)*
              (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹)*
          (GeneralLinearGroup.map (algebraMap L A)
            (targetInner m (Fin n) L (J x.val.left)
              (wrapInner (Fin n) L p (f/r) (m+1) b true (J x.val.left)) j))⁻¹)=
        (fun j=>GeneralLinearGroup.map (algebraMap L A) C0*
          PairedCyclicProductToralDomainR9.primalPolynomial L p D.raw.toMatrixData A g j*
          (GeneralLinearGroup.map (algebraMap L A) C0)⁻¹)) ∧
      Nonempty (PairedCyclicProductToralDomainR9.ReturnIdentification L p F m D0 D.raw) ∧
      TypeAOriginalOrderedSchemeComparisonR10.Comparison m n L p (f/r) b true
        v E C0 (J x.val.left)
        (wrapInner (Fin n) L p (f/r) (m+1) b true (J x.val.left))
        (fun j=>(H j).val) WF := by
  obtain ⟨H,C,v,m,hpositive,D,hr,hdegree,hH0,hC0,hCH,hv,hstep,hwrap,hD,hprim,hdual,hperm,hsquare,hreturn⟩ :=
    SourceSelectedPairedReturnR10.Unitary.exists_selected_paired_return
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
      (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx
  have hzero : (H 0).val=1 := congrArg Subtype.val hH0
  have hs : ∀j, J x.val.left*matrixAction L (iterateFrobeniusEquiv L p (f/r)) b
      (C0*(H j).val)=C0*(H (j+1)).val*permutationUnit L v := by
    simpa only [hCH] using hstep
  have hw : C0⁻¹*wrapInner (Fin n) L p (f/r) (m+1) b true (J x.val.left)*
      matrixAction L (iterateFrobeniusEquiv L p (f/r)) (wrapGraph (m+1) b true)
        (C0*(H m).val)=permutationUnit L (E*(v^m)⁻¹) := by
    simpa only [hC0,hCH] using hwrap
  have hcomparison := TypeAOriginalOrderedSchemeComparisonR10.comparison m n L p (f/r)
    b true v E C0 (J x.val.left)
    (wrapInner (Fin n) L p (f/r) (m+1) b true (J x.val.left))
    (fun j=>(H j).val) WF hzero hs hw hv
    (SourceReferenceTorusFullFFibersR9.Unitary.standardIndex_fibers F L d n lam z hgraph)
    (fun j=>(H j).property)
  exact ⟨H,C,v,m,hpositive,D,hr,hdegree,hH0,hC0,hCH,hv,hstep,hwrap,hD,hprim,hdual,hperm,hsquare,hreturn,hcomparison⟩

end Unitary

end Feit.SourceSelectedPairedSchemeComparisonR10
