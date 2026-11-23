import Feit.MatrixMixedResidualR9
import Feit.SourceUnitaryRegularSourceWordR8
import Feit.SourceUnitaryMixedPairedActionR7
import Feit.SourceUnitaryRationalSubgroupR6
import Feit.WeightCentralizerReindexR6
import Feit.WeightFiberCycleR6

/-! The literal original GU mixed word has a residual in the SAME weight
centralizer times its constructed fibre-preserving permutation. The original
left matrix, embedding, Lang solution and Levi member are retained. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryMixedResidualR9
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 MatrixPermutationConjugationR3
open CorrectedAutomorphismNormR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
variable [Algebra (ZMod p) K] (f : ℕ) (hq : Nat.card F=p^f)
variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "idx" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => W ∘ (idx).symm
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "J" => (unitEmbedding e.toRingHom).comp (standardGU F K hquad n).subtype

variable (k : ℕ)
variable (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f
local notation "t" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f
local notation "va" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam false k c1 hc1
local notation "vt" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam true 0 c2 hc2

def residual (l : LL) : GeneralLinearGroup (Fin n) L := C0⁻¹*J l.val*C0

def permutation (b : Bool) (m : ℕ) : Equiv.Perm (Fin n) := (if b then vt else 1)*va^m

local notation "Rof" => residual (F:=F) (L:=L) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (K:=K) (hquad:=hquad) (e:=e) (z:=z) (hgraph:=hgraph)
local notation "vof" => permutation (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)

theorem residual_mem (l : LL) : Rof l∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L := by
  let q := SourceUnitaryRationalSubgroupR6.backMatrix F L d n lam hn hLang K hquad e l.val
  have hq0 : q∈GeneralLinearWeightCentralizerR6.centralizer _ W L :=
    (SourceUnitaryRationalSubgroupR6.mem_rationalL F L d n lam hn hLang K hquad e W l.val).mp l.property
  have hq1 := (WeightCentralizerReindexR6.linearEquiv_mem idx W WF
    (by intro i;simp only [Function.comp_apply,Equiv.symm_apply_apply]) L q).mpr hq0
  change SourceUnitaryFixedReindexR6.reindexGL F L d n lam q∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L at hq1
  simpa only [q,SourceUnitaryRationalSubgroupR6.backMatrix,MulEquiv.apply_symm_apply,residual,MonoidHom.comp_apply,Subgroup.subtype_apply] using hq1

include hn in
theorem permutation_fibers (b : Bool) (m : ℕ) (i j : Fin n) :
    WF (vof b m i)=WF (vof b m j) ↔ WF i=WF j := by
  have ha : ∀i j,WF (va i)=WF (va j) ↔ WF i=WF j :=
    SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph false k c1 hc1
  have ht : ∀i j,WF (vt i)=WF (vt j) ↔ WF i=WF j :=
    SourceUnitaryMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph true 0 c2 hc2
  have hm := WeightFiberCycleR6.power_preserves (Fin n) WF va ha m i j
  cases b
  · simpa only [permutation,Bool.false_eq_true,if_false,one_mul] using hm
  · change WF (vt ((va^m) i))=WF (vt ((va^m) j)) ↔ WF i=WF j
    exact (ht _ _).trans hm

include hq in
private theorem graph_embedding (g : standardGU F K hquad n) :
    J (StandardUnitaryRegularActionR8.regularAction F K hquad n p (t).right g)=
      matrixAction L (iterateFrobeniusEquiv L p 0) true (J g) := by
  change unitEmbedding e.toRingHom
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p
      (StandardUnitaryRegularWordR8.preferred F K hquad p f (if true then 1 else 0) 0) g).val=
        matrixAction L (iterateFrobeniusEquiv L p 0) true (unitEmbedding e.toRingHom g.val)
  rw [StandardUnitaryRegularMatrixR8.preferred_action F K hquad n p f hq true 0]
  exact UnitaryPrimeWordEmbeddingR7.word_embedding F K hquad p L e n 0 true g

include hq in
private theorem field_left_power (m : ℕ) :
    J (a^m).left=orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) false) (J (a).left) m :=
  StandardRegularNormEmbeddingR8.Unitary.left_power F K L hquad n p e f hq
    (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn false k c1 hc1 hLang K hquad e) false k m

include hq in
private theorem mixed_left (l : LL) (b : Bool) (m : ℕ) :
    J (reg l.val*t^(if b then 1 else 0)*a^m).left=
      J l.val*(if b then J (t).left else 1)*
      matrixAction L (iterateFrobeniusEquiv L p 0) b
        (orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) false) (J (a).left) m) := by
  have hleft : (reg l.val*t^(if b then 1 else 0)*a^m).left=
      l.val*(t^(if b then 1 else 0)).left*
        StandardUnitaryRegularActionR8.regularAction F K hquad n p (t^(if b then 1 else 0)).right (a^m).left := by
    change (l.val*StandardUnitaryRegularActionR8.regularAction F K hquad n p 1 (t^(if b then 1 else 0)).left)*
      StandardUnitaryRegularActionR8.regularAction F K hquad n p (1*(t^(if b then 1 else 0)).right) (a^m).left=_
    simp only [map_one,MulAut.one_apply,one_mul]
  rw [hleft,map_mul,map_mul]
  cases b
  · simp only [Bool.false_eq_true,if_false,pow_zero]
    change J l.val*J (1:standardGU F K hquad n)*(J (StandardUnitaryRegularActionR8.regularAction F K hquad n p 1 (a^m).left))=_
    simp only [map_one,MulAut.one_apply]
    change J l.val*1*J (a^m).left=J l.val*1*MatrixPrimeFrobeniusR6.coefficientFrobenius (Fin n) L p 0 _
    rw [MatrixPrimeFrobeniusR6.coefficient_zero]
    exact congrArg (fun y=>J l.val*1*y) (field_left_power F L p d n lam hn hLang K hquad e f hq k c1 hc1 m)
  · simp only [if_true,pow_one]
    rw [graph_embedding F L p d n lam hn hLang K hquad e f hq c2 hc2,
      field_left_power F L p d n lam hn hLang K hquad e f hq k c1 hc1]

include hq in
theorem mixed_residual (l : LL) (b : Bool) (m : ℕ) :
    C0⁻¹*J (reg l.val*t^(if b then 1 else 0)*a^m).left*
      matrixAction L (iterateFrobeniusEquiv L p (k*m)) b C0=
      Rof l*permutationUnit L (vof b m) := by
  apply MatrixMixedResidualR9.mixed_residual (Fin n) L p C0 (Rof l) _ (J l.val)
    (if b then J (t).left else 1) (J (a).left) (if b then vt else 1) va b k m
  · dsimp only [residual]
    group
  · cases b
    · change 1=C0*permutationUnit L (1:Equiv.Perm (Fin n))*
        (MatrixPrimeFrobeniusR6.coefficientFrobenius (Fin n) L p 0 C0)⁻¹
      rw [MatrixPrimeFrobeniusR6.coefficient_zero]
      simp only [permutationUnit,map_one,mul_one,MulAut.one_apply,mul_inv_cancel]
    · exact SourceUnitaryWholeWordRecognitionR8.inner_embedding F L p d n lam hn true 0 c2 hc2 hLang K hquad e
  · exact SourceUnitaryWholeWordRecognitionR8.inner_embedding F L p d n lam hn false k c1 hc1 hLang K hquad e
  · exact mixed_left F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b m

include hq in
theorem residual_of_eq (x : Ext) (l : LL) (b : Bool) (m : ℕ)
    (hx : x=reg l.val*t^(if b then 1 else 0)*a^m) :
    C0⁻¹*J x.left*matrixAction L (iterateFrobeniusEquiv L p (k*m)) b C0=
      Rof l*permutationUnit L (vof b m) := by
  rw [hx]
  exact mixed_residual F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 l b m

end Feit.SourceUnitaryMixedResidualR9
