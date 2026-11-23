import Feit.SourceLinearB00AlgebraicActionR8
import Feit.SourceSpecialWordDiagonalR8
import Feit.ScalarLabelZeroFieldGraphR8
import Feit.ConjugateWeightedUnipotentR8
import Feit.WeightCentralizerReindexR6

/-! Every element of the SAME original B00 preserves the positive subgroup
of the selected all-pair weights. The proof uses the actual all-L square of
the already chosen special word and its retained diagonal correction. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearB00PositiveR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang


open FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => W ∘ (idx).symm
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "T" => SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
variable (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "t" => SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang true 0 c hc
local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang W c hc
local notation "act" => SourceLinearB00AlgebraicActionR8.action F L p d n lam hn hLang W c hc
local notation "tt" => SourceLinearB00AlgebraicActionR8.graphElement F L p d n lam hn hLang W c hc

def positive (r : ℤ) (hr : 0<r) : Subgroup (GeneralLinearGroup (Fin n) L) :=
  (WeightedUnipotentSubgroupsR2.unitSubgroup L WF r hr).map (MulAut.conj H).toMonoidHom

theorem regular_preserves (r : ℤ) (hr : 0<r) (l : LL) (x : GeneralLinearGroup (Fin n) L) :
    act (SourceLinearB00AlgebraicActionR8.regularElement F L p d n lam hn hLang W c hc l) x∈
      positive F L d n lam hn hLang z hgraph r hr ↔x∈positive F L d n lam hn hLang z hgraph r hr := by
  let q := SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang l.val
  let C := SourceLinearFixedReindexR6.reindexGL F L d n lam q
  have hC : C∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
    (WeightCentralizerReindexR6.linearEquiv_mem idx W WF
      (by intro i;simp only [Function.comp_apply,Equiv.symm_apply_apply]) L q).mpr
      ((SourceLinearRationalWeightSubgroupR6.mem_rationalL F L d n lam hn hLang W l.val).mp l.property)
  have he : unitEmbedding (algebraMap F L) l.val=H*C*H⁻¹ := by
    have hh := SourceLinearLangChoiceR6.fixedToStandard_embedding F L d n lam hn hLang ((T).symm l.val)
    rw [MulEquiv.apply_symm_apply] at hh
    exact hh
  apply ConjugateWeightedUnipotentR8.transported_inner_mem_iff (Fin n) L WF r hr
    (MulAut.conj H) _ ⟨C,hC⟩ _ x
  intro g
  rw [SourceLinearB00AlgebraicActionR8.regular_action]
  change unitEmbedding (algebraMap F L) l.val*(H*g*H⁻¹)*(unitEmbedding (algebraMap F L) l.val)⁻¹=H*(C*g*C⁻¹)*H⁻¹
  rw [he]
  group

theorem graph_action : act tt=MulAut.conj (unitEmbedding (algebraMap F L) (t).left)*
    (inverseTranspose (I:=Fin n) (K:=L)) := by
  apply MulEquiv.ext
  intro g
  rw [SourceLinearB00AlgebraicActionR8.action,MonoidHom.comp_apply,
    StandardLinearKernelAlgebraicActionR8.action_apply]
  change unitEmbedding (algebraMap F L) (t).left*
    StandardLinearRegularActionR8.graphHom L (Fin n) (Multiplicative.ofAdd (1:ZMod 2)) g*
      (unitEmbedding (algebraMap F L) (t).left)⁻¹=_
  simp only [StandardLinearRegularActionR8.graphHom,show Multiplicative.ofAdd (1:ZMod 2)≠1 by decide,ite_false]
  rfl

theorem graph_preserves (r : ℤ) (hr : 0<r) (x : GeneralLinearGroup (Fin n) L) :
    act tt x∈positive F L d n lam hn hLang z hgraph r hr ↔
      x∈positive F L d n lam hn hLang z hgraph r hr := by
  let v := SourceLinearOrbitPairedActionR7.permutation F L p d n lam true 0 c hc
  let D := SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang true 0 c hc
  have hD : D∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
    SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang true 0 c hc WF
  have hv : ∀i,WF (v i)=-WF i :=
    ScalarLabelZeroFieldGraphR8.transferred_reverse L p (scalarFrobenius F L) d n lam c.val hc z.val hgraph idx
  apply ConjugateWeightedUnipotentR8.transported_graph_mem_iff (Fin n) L WF r hr
    (MulAut.conj H) (act tt) v hv ⟨D,hD⟩ _ x
  intro g
  rw [graph_action]
  have hh := SourceSpecialWordMatrixR8.Linear.all_matrix_square F L p d n lam hn hLang true 0 c hc g
  have hz : StandardUnitaryMatrixActionsR7.matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) true=
      (inverseTranspose (I:=Fin n) (K:=L)) := by
    change (inverseTranspose (I:=Fin n) (K:=L))*MatrixPrimeFrobeniusR6.coefficientFrobenius (Fin n) L p 0=_
    rw [MatrixPrimeFrobeniusR6.coefficient_zero,mul_one]
  rw [hz,ScalarLabelZeroFieldGraphR8.ambient_zero] at hh
  exact hh

theorem preserves (b : B00) (r : ℤ) (hr : 0<r) (x : GeneralLinearGroup (Fin n) L) :
    act b x∈positive F L d n lam hn hLang z hgraph r hr ↔
      x∈positive F L d n lam hn hLang z hgraph r hr := by
  apply ConjugateWeightedUnipotentR8.generated_preserves ((LL).map reg) t act
    (positive F L d n lam hn hLang z hgraph r hr) _ _ b x
  · rintro _ ⟨l,hl,rfl⟩
    exact regular_preserves F L p d n lam hn hLang z hgraph c hc r hr ⟨l,hl⟩
  · exact graph_preserves F L p d n lam hn hLang z hgraph c hc r hr

end Feit.SourceLinearB00PositiveR8
