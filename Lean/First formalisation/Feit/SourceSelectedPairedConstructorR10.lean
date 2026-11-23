import Feit.SourceSelectedFrameWrapR9
import Feit.TypeAOrderedPairedConstructorR10

/-! WORK ONLY, pending native868 gates and exact constructor/parent passes.
The paired ordered datum is built from the original selected mixed generator,
its SAME-weight Levi frames, its smaller field degree and original full-F index.
No return, toral-source extension or published-input applicability is claimed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceSelectedPairedConstructorR10
open TypeAPrimeGraphWrapChartsR9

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

include hq in
theorem exists_selected_paired_datum (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi))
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
      (∀j, D.reference.permutation j=TypeAOrderedFrameReturnR10.arrowPermutation m v E j) := by
  obtain ⟨H,C,v,m,hr,hdegree,hH0,hC0,hCH,hv,hclose,hstep,hwrap,hchart⟩ :=
    SourceSelectedFrameWrapR9.Linear.exists_selected_frame_wrap
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx
  have hf : 0<f := by
    have hc : 1<Nat.card F := Finite.one_lt_card
    by_contra h
    have hf0 : f=0 := by omega
    rw [hf0,pow_zero] at hq
    omega
  have hstep_pos : 0<f/r := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hfzero : f=0 := by simpa only [hz,zero_mul] using hdegree.symm
    exact (Nat.ne_of_gt hf) hfzero
  let Hfin : PairedCyclicProductToralDomainR9.Index m → GeneralLinearGroup (Fin n) L :=
    fun j=>(H j.val).val
  have hHfin : ∀j, Hfin j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
    fun j=>(H j.val).property
  have hE : ∀i j, WF (E i)=WF (E j) ↔ WF i=WF j :=
    SourceReferenceTorusFullFFibersR9.Linear.standardIndex_fibers F L d n lam z hgraph
  let D := TypeAOrderedPairedConstructorR10.datum m n WF v E hv hE
    F L p hn (f/r) hstep_pos b false Hfin hHfin
  exact ⟨H,C,v,m,hstep_pos,D,hr,hdegree,hH0,hC0,hCH,hv,hstep,hwrap,rfl,
    (fun _=>rfl),(fun _=>rfl),(fun _=>rfl)⟩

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

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_selected_paired_datum (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))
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
      (∀j, D.reference.permutation j=TypeAOrderedFrameReturnR10.arrowPermutation m v E j) := by
  obtain ⟨H,C,v,m,hr,hdegree,hH0,hC0,hCH,hv,hclose,hstep,hwrap,hchart⟩ :=
    SourceSelectedFrameWrapR9.Unitary.exists_selected_frame_wrap
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx
  have hf : 0<f := by
    have hc : 1<Nat.card F := Finite.one_lt_card
    by_contra h
    have hf0 : f=0 := by omega
    rw [hf0,pow_zero] at hq
    omega
  have hstep_pos : 0<f/r := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hfzero : f=0 := by simpa only [hz,zero_mul] using hdegree.symm
    exact (Nat.ne_of_gt hf) hfzero
  let Hfin : PairedCyclicProductToralDomainR9.Index m → GeneralLinearGroup (Fin n) L :=
    fun j=>(H j.val).val
  have hHfin : ∀j, Hfin j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
    fun j=>(H j.val).property
  have hE : ∀i j, WF (E i)=WF (E j) ↔ WF i=WF j :=
    SourceReferenceTorusFullFFibersR9.Unitary.standardIndex_fibers F L d n lam z hgraph
  let D := TypeAOrderedPairedConstructorR10.datum m n WF v E hv hE
    F L p hn (f/r) hstep_pos b true Hfin hHfin
  exact ⟨H,C,v,m,hstep_pos,D,hr,hdegree,hH0,hC0,hCH,hv,hstep,hwrap,rfl,
    (fun _=>rfl),(fun _=>rfl),(fun _=>rfl)⟩

end Unitary

end Feit.SourceSelectedPairedConstructorR10
