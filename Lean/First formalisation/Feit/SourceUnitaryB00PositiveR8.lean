import Feit.SourceUnitaryB00AlgebraicActionR8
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
namespace Feit.SourceUnitaryB00PositiveR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
variable [Algebra (ZMod p) K] (f : ℕ) (hq : Nat.card F=p^f)
local notation "s" => SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e


open FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3
variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "idx" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => W ∘ (idx).symm
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "T" => SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
variable (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "t" => SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f true 0 c hc
local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f W c hc
local notation "act" => SourceUnitaryB00AlgebraicActionR8.action F L p d n lam hn hLang K hquad e f W c hc hq
local notation "tt" => SourceUnitaryB00AlgebraicActionR8.graphElement F L p d n lam hn hLang K hquad e f W c hc

def positive (r : ℤ) (hr : 0<r) : Subgroup (GeneralLinearGroup (Fin n) L) :=
  (WeightedUnipotentSubgroupsR2.unitSubgroup L WF r hr).map (MulAut.conj H).toMonoidHom

theorem regular_preserves (r : ℤ) (hr : 0<r) (l : LL) (x : GeneralLinearGroup (Fin n) L) :
    act (SourceUnitaryB00AlgebraicActionR8.regularElement F L p d n lam hn hLang K hquad e f W c hc l) x∈
      positive F L d n lam hn hLang z hgraph r hr ↔x∈positive F L d n lam hn hLang z hgraph r hr := by
  let q := SourceUnitaryRationalSubgroupR6.backMatrix F L d n lam hn hLang K hquad e l.val
  let C := SourceUnitaryFixedReindexR6.reindexGL F L d n lam q
  have hC : C∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
    (WeightCentralizerReindexR6.linearEquiv_mem idx W WF
      (by intro i;simp only [Function.comp_apply,Equiv.symm_apply_apply]) L q).mpr
      ((SourceUnitaryRationalSubgroupR6.mem_rationalL F L d n lam hn hLang K hquad e W l.val).mp l.property)
  have he : unitEmbedding e.toRingHom l.val.val=H*C*H⁻¹ := by
    have hh := SourceUnitaryLangDescentR6.equiv_embedding F L d n lam hn hLang K hquad e ((T).symm l.val)
    rw [MulEquiv.apply_symm_apply] at hh
    rw [SourceUnitaryRationalSubgroupR6.inverse_matrix] at hh
    exact hh
  apply ConjugateWeightedUnipotentR8.transported_inner_mem_iff (Fin n) L WF r hr
    (MulAut.conj H) _ ⟨C,hC⟩ _ x
  intro g
  rw [SourceUnitaryB00AlgebraicActionR8.regular_action]
  change unitEmbedding e.toRingHom l.val.val*(H*g*H⁻¹)*(unitEmbedding e.toRingHom l.val.val)⁻¹=H*(C*g*C⁻¹)*H⁻¹
  rw [he]
  group

theorem graph_action : act tt=MulAut.conj (unitEmbedding e.toRingHom (t).left.val)*
    (inverseTranspose (I:=Fin n) (K:=L)) := by
  have hne : UnitaryPreferredFieldQuotientR8.prime F K hquad p^f≠1 := by
    intro he
    have ho := UnitaryPreferredFieldQuotientR8.graph_order F K hquad p f hq
    rw [he,orderOf_one] at ho
    omega
  apply MulEquiv.ext
  intro g
  rw [SourceUnitaryB00AlgebraicActionR8.action,MonoidHom.comp_apply,
    StandardUnitaryKernelAlgebraicActionR8.action_apply]
  change unitEmbedding e.toRingHom (t).left.val*
    (if UnitaryPreferredFieldQuotientR8.prime F K hquad p^f=1 then g else inverseTranspose g)*
      (unitEmbedding e.toRingHom (t).left.val)⁻¹=_
  rw [if_neg hne]
  rfl

theorem graph_preserves (r : ℤ) (hr : 0<r) (x : GeneralLinearGroup (Fin n) L) :
    act tt x∈positive F L d n lam hn hLang z hgraph r hr ↔
      x∈positive F L d n lam hn hLang z hgraph r hr := by
  let v := SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam true 0 c hc
  let D := SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e true 0 c hc
  have hD : D∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
    SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e true 0 c hc WF
  have hv : ∀i,WF (v i)=-WF i :=
    ScalarLabelZeroFieldGraphR8.transferred_reverse L p (inverseFrobenius F L) d n lam c.val hc z.val hgraph idx
  apply ConjugateWeightedUnipotentR8.transported_graph_mem_iff (Fin n) L WF r hr
    (MulAut.conj H) (act tt) v hv ⟨D,hD⟩ _ x
  intro g
  rw [graph_action]
  have hh := SourceSpecialWordMatrixR8.Unitary.all_matrix_square F L p d n lam hn hLang K hquad e true 0 c hc g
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
    exact regular_preserves F L p d n lam hn hLang K hquad e f hq z hgraph c hc r hr ⟨l,hl⟩
  · exact graph_preserves F L p d n lam hn hLang K hquad e f hq z hgraph c hc r hr

end Feit.SourceUnitaryB00PositiveR8
