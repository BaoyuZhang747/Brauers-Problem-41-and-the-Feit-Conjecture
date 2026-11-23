import Feit.SourceSelectedMixedResidualR9
import Feit.TypeARecursiveLeviFramesR9

/-! Actual forward frames for the selected original mixed generator. Every
frame correction lies in the SAME standard equality-weight Levi, and every
adjacent arrow has the constructed fibre permutation. No fixed torus for the
smaller word, Lang equation or wrap closure is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceSelectedLeviFramesR9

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

include hq in
theorem exists_selected_frames (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    ∃ (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L)
      (C : ℕ → GeneralLinearGroup (Fin n) L) (v : Equiv.Perm (Fin n)),
      H 0=1 ∧ C 0=C0 ∧ (∀ j, C j=C0*(H j).val) ∧
      (∀ i j, WF (v i)=WF (v j) ↔ WF i=WF j) ∧
      ∀ j, J x.val.left*matrixAction L (iterateFrobeniusEquiv L p (f/r)) b (C j)=
        C (j+1)*permutationUnit L v := by
  obtain ⟨R,v,hv,hr⟩ := SourceSelectedMixedResidualR9.Linear.exists_selected_residual
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx
  let H := TypeARecursiveLeviFramesR9.frame (Fin n) L WF v hv b
    (iterateFrobeniusEquiv L p (f/r)) R
  let C := TypeARecursiveLeviFramesR9.chartFrame (Fin n) L WF v hv b
    (iterateFrobeniusEquiv L p (f/r)) R C0
  have hr' : C0⁻¹*J x.val.left*MatrixSemilinearBaseChangeR8.word (Fin n) L
      (iterateFrobeniusEquiv L p (f/r)).toRingHom b C0=R.val*permutationUnit L v := by
    simpa only [MatrixSemilinearBaseChangeR8.word_field] using hr
  refine ⟨H,C,v,rfl,?_,(fun _=>rfl),hv,?_⟩
  · exact TypeARecursiveLeviFramesR9.chartFrame_zero (Fin n) L WF v hv b
      (iterateFrobeniusEquiv L p (f/r)) R C0
  · intro j
    simpa only [MatrixSemilinearBaseChangeR8.word_field] using
      (TypeARecursiveLeviFramesR9.chartFrame_step (Fin n) L WF v hv b
        (iterateFrobeniusEquiv L p (f/r)) R C0 (J x.val.left) hr' j)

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

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_selected_frames (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    ∃ (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L)
      (C : ℕ → GeneralLinearGroup (Fin n) L) (v : Equiv.Perm (Fin n)),
      H 0=1 ∧ C 0=C0 ∧ (∀ j, C j=C0*(H j).val) ∧
      (∀ i j, WF (v i)=WF (v j) ↔ WF i=WF j) ∧
      ∀ j, J x.val.left*matrixAction L (iterateFrobeniusEquiv L p (f/r)) b (C j)=
        C (j+1)*permutationUnit L v := by
  obtain ⟨R,v,hv,hr⟩ := SourceSelectedMixedResidualR9.Unitary.exists_selected_residual
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx
  let H := TypeARecursiveLeviFramesR9.frame (Fin n) L WF v hv b
    (iterateFrobeniusEquiv L p (f/r)) R
  let C := TypeARecursiveLeviFramesR9.chartFrame (Fin n) L WF v hv b
    (iterateFrobeniusEquiv L p (f/r)) R C0
  have hr' : C0⁻¹*J x.val.left*MatrixSemilinearBaseChangeR8.word (Fin n) L
      (iterateFrobeniusEquiv L p (f/r)).toRingHom b C0=R.val*permutationUnit L v := by
    simpa only [MatrixSemilinearBaseChangeR8.word_field] using hr
  refine ⟨H,C,v,rfl,?_,(fun _=>rfl),hv,?_⟩
  · exact TypeARecursiveLeviFramesR9.chartFrame_zero (Fin n) L WF v hv b
      (iterateFrobeniusEquiv L p (f/r)) R C0
  · intro j
    simpa only [MatrixSemilinearBaseChangeR8.word_field] using
      (TypeARecursiveLeviFramesR9.chartFrame_step (Fin n) L WF v hv b
        (iterateFrobeniusEquiv L p (f/r)) R C0 (J x.val.left) hr' j)

end Unitary

end Feit.SourceSelectedLeviFramesR9
