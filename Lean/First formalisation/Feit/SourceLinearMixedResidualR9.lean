import Feit.MatrixMixedResidualR9
import Feit.SourceLinearRegularSourceWordR8
import Feit.SourceLinearMixedPairedActionR7
import Feit.SourceLinearRationalSupplementR7
import Feit.WeightFiberCycleR6

/-! The original GL mixed generator has a SAME-frame residual in the actual
equal-weight Levi times a fibre-preserving permutation. Its rational Levi
factor is retained as a general matrix, with no monomiality assertion. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearMixedResidualR9
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 MatrixPermutationConjugationR3 CorrectedAutomorphismNormR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
  (k : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => W ∘ (idx).symm
local notation "C" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "oldA" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang
local notation "oldT" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang
local notation "J" => unitEmbedding (algebraMap F L)
local notation "vA" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam false k c1 hc1
local notation "vT" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam true 0 c2 hc2

def residual (l : LL) : GeneralLinearGroup (Fin n) L :=
  SourceLinearRationalSupplementR7.toBlock F L d n lam hn hLang W l

theorem residual_embedding (l : LL) : J l.val=C*residual F L d n lam hn hLang z hgraph l*C⁻¹ :=
  SourceLinearRationalSupplementR7.toBlock_embedding F L d n lam hn hLang W l

theorem residual_mem (l : LL) : residual F L d n lam hn hLang z hgraph l∈
    GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L := by
  let q := SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang l.val
  exact (WeightCentralizerReindexR6.linearEquiv_mem idx W WF
    (by intro i;simp only [Function.comp_apply,Equiv.symm_apply_apply]) L q).mpr
      ((SourceLinearRationalWeightSubgroupR6.mem_rationalL F L d n lam hn hLang W l.val).mp l.property)

def mixedPermutation (b : Bool) (m : ℕ) : Equiv.Perm (Fin n) :=
  (if b then vT else 1)*vA^m

include hn in
theorem mixedPermutation_fibers (b : Bool) (m : ℕ) (i j : Fin n) :
    WF (mixedPermutation F L p d n lam k c1 hc1 c2 hc2 b m i)=
      WF (mixedPermutation F L p d n lam k c1 hc1 c2 hc2 b m j) ↔ WF i=WF j := by
  have ha := SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph false k c1 hc1
  have ht := SourceLinearMixedPairedActionR7.permutation_fibers F L p d n lam hn z hgraph true 0 c2 hc2
  have hp := WeightFiberCycleR6.power_preserves (Fin n) WF vA ha m i j
  cases b
  · simpa only [mixedPermutation,Bool.false_eq_true,if_false,one_mul] using hp
  · change WF (vT ((vA^m) i))=WF (vT ((vA^m) j)) ↔ WF i=WF j
    exact (ht ((vA^m) i) ((vA^m) j)).trans hp

theorem mixed_left (l : LL) (b : Bool) (m : ℕ) :
    J (reg l.val*(oldT)^(if b then 1 else 0)*(oldA)^m).left=
      J l.val*J ((oldT)^(if b then 1 else 0)).left*
        matrixAction L (iterateFrobeniusEquiv L p 0) b
          (orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) false) (J (oldA).left) m) := by
  have hp : J ((oldA)^m).left=
      orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) false) (J (oldA).left) m :=
    StandardRegularNormEmbeddingR8.Linear.left_power F L n p (oldA).left false k m
  have hl (u : StandardLinearRegularExtensionR8.Extension F n p) :
      (reg l.val*u).left=l.val*u.left := by
    change l.val*StandardLinearRegularActionR8.productAction F (Fin n) p 1 u.left=_
    rw [map_one]
    rfl
  have hr (u : StandardLinearRegularExtensionR8.Extension F n p) :
      (reg l.val*u).right=u.right := one_mul _
  cases b
  · simp only [Bool.false_eq_true,if_false,pow_zero,mul_one]
    rw [hl,map_mul,hp]
    have hz : matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) false=1 :=
      MatrixPrimeFrobeniusR6.coefficient_zero (Fin n) L p
    rw [hz]
    simp only [SemidirectProduct.one_left,map_one,mul_one,MulAut.one_apply]
  · simp only [if_true,pow_one]
    rw [SemidirectProduct.mul_left,hl,hr,map_mul,map_mul]
    have he (u : GeneralLinearGroup (Fin n) F) :
        J (StandardLinearRegularActionR8.productAction F (Fin n) p (oldT).right u)=
          matrixAction L (iterateFrobeniusEquiv L p 0) true (J u) := by
      change J (StandardLinearRegularActionR8.productAction F (Fin n) p
        (StandardLinearRegularWordR8.preferred F p (if true then 1 else 0) 0) u)=_
      rw [StandardLinearRegularMatrixR8.preferred_action]
      exact MatrixGraphFieldWordR7.word_embedding (Fin n) L F (algebraMap F L) true
        (SourceOptionalWordActionR8.linearPrimeRing F p 0) (iterateFrobeniusEquiv L p 0)
        (SourceOptionalWordActionR8.linearPrimeRing_extension F L p 0) u
    rw [he,hp]

theorem mixed_residual (l : LL) (b : Bool) (m : ℕ) :
    C⁻¹*J (reg l.val*(oldT)^(if b then 1 else 0)*(oldA)^m).left*
      matrixAction L (iterateFrobeniusEquiv L p (k*m)) b C=
        residual F L d n lam hn hLang z hgraph l*
          permutationUnit L (mixedPermutation F L p d n lam k c1 hc1 c2 hc2 b m) := by
  have ht : J ((oldT)^(if b then 1 else 0)).left=
      C*permutationUnit L (if b then vT else 1)*
        (matrixAction L (iterateFrobeniusEquiv L p 0) b C)⁻¹ := by
    cases b
    · simp only [Bool.false_eq_true,if_false,pow_zero,SemidirectProduct.one_left,map_one]
      have hz : matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) false=1 :=
        MatrixPrimeFrobeniusR6.coefficient_zero (Fin n) L p
      rw [hz]
      simp only [MulAut.one_apply,permutationUnit,map_one,mul_one,mul_inv_cancel]
    · simpa only [if_true,pow_one,SourceLinearRegularSourceWordR8.sourceWord,
        StandardLinearRegularWordR8.word] using
        (SourceLinearWholeWordRecognitionR8.inner_embedding F L p d n lam hn true 0 c2 hc2 hLang)
  exact MatrixMixedResidualR9.mixed_residual (Fin n) L p C
    (residual F L d n lam hn hLang z hgraph l)
    (J (reg l.val*(oldT)^(if b then 1 else 0)*(oldA)^m).left)
    (J l.val) (J ((oldT)^(if b then 1 else 0)).left) (J (oldA).left)
    (if b then vT else 1) vA b k m
    (residual_embedding F L d n lam hn hLang z hgraph l) ht
    (SourceLinearWholeWordRecognitionR8.inner_embedding F L p d n lam hn false k c1 hc1 hLang)
    (mixed_left F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m)

theorem residual_of_eq (x : StandardLinearRegularExtensionR8.Extension F n p)
    (l : LL) (b : Bool) (m : ℕ) (hx : x=reg l.val*(oldT)^(if b then 1 else 0)*(oldA)^m) :
    C⁻¹*J x.left*matrixAction L (iterateFrobeniusEquiv L p (k*m)) b C=
      residual F L d n lam hn hLang z hgraph l*
        permutationUnit L (mixedPermutation F L p d n lam k c1 hc1 c2 hc2 b m) := by
  rw [hx]
  exact mixed_residual F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 l b m

end Feit.SourceLinearMixedResidualR9
