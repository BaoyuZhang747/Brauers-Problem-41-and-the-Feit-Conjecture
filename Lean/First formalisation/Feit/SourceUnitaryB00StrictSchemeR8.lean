import Feit.SourceUnitaryB00AlgebraicActionR8
import Feit.SourceB00SchemeActionR8
import Feit.SpecialLinearStrictSchemeNormalizerR8
import Feit.SchemeGeneratedNormalizerR8
import Feit.SourceSpecialWordDiagonalR8
import Feit.ScalarLabelZeroFieldGraphR8
import Feit.ConjugateWeightedUnipotentR8
import Feit.WeightCentralizerReindexR6

/-! The SAME original B00 acts on the actual strict SL subgroup scheme.
Full GL centralizer-inner conjugation and the exact chosen special graph
matrix give all-algebra inclusion squares; generation and monomorphism give
the genuine restricted homomorphism. No L-point density is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceUnitaryB00StrictSchemeR8
open SchemeAutomorphismNormalizerR8 SpecialLinearInnerGraphSchemeR8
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

local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "schemeAct" => SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c hc hq

theorem regular_action (l : LL) :
    schemeAct (SourceUnitaryB00AlgebraicActionR8.regularElement F L p d n lam hn hLang K hquad e f W c hc l)=
      innerHom L (Fin n) (unitEmbedding e.toRingHom l.val.val) := by
  rw [SourceB00SchemeActionR8.Unitary.action_element]
  rw [StandardKernelSchemeActionR8.Unitary.sign_apply]
  change (innerHom L (Fin n) (unitEmbedding e.toRingHom l.val.val)) * graphHom L (Fin n) (if (1:K≃ₐ[ZMod p]K)=1 then 1 else Multiplicative.ofAdd (1:ZMod 2))=_
  rw [if_pos rfl,map_one,mul_one]

theorem graph_action : schemeAct tt=innerHom L (Fin n) (unitEmbedding e.toRingHom (t).left.val)*graphAut L (Fin n) := by
  have hne : UnitaryPreferredFieldQuotientR8.prime F K hquad p^f≠1 := by
    intro he
    have ho := UnitaryPreferredFieldQuotientR8.graph_order F K hquad p f hq
    rw [he,orderOf_one] at ho
    omega
  rw [SourceB00SchemeActionR8.Unitary.action_element]
  rw [StandardKernelSchemeActionR8.Unitary.sign_apply]
  change (innerHom L (Fin n) (unitEmbedding e.toRingHom (t).left.val)) * graphHom L (Fin n)
    (if UnitaryPreferredFieldQuotientR8.prime F K hquad p^f=1 then 1 else Multiplicative.ofAdd (1:ZMod 2))=_
  rw [if_neg hne]
  change (innerHom L (Fin n) (unitEmbedding e.toRingHom (t).left.val)) *
    (if Multiplicative.ofAdd (1:ZMod 2)=1 then 1 else graphAut L (Fin n))=_
  rw [if_neg (by decide)]

def inclusion : U ⟶ G := SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF H

local instance inclusionMono : Mono (inclusion F L d n lam hn hLang z hgraph) :=
  SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion_mono L (Fin n) WF H

theorem regular_normalizes (l : LL) :
    schemeAct (SourceUnitaryB00AlgebraicActionR8.regularElement F L p d n lam hn hLang K hquad e f W c hc l)∈
      normalizer (inclusion F L d n lam hn hLang z hgraph) := by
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
  rw [regular_action,he]
  exact SpecialLinearStrictSchemeNormalizerR8.conjugated_inner_mem L (Fin n) WF H ⟨C,hC⟩

theorem graph_normalizes : schemeAct tt∈normalizer (inclusion F L d n lam hn hLang z hgraph) := by
  let v := SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam true 0 c hc
  let D := SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e true 0 c hc
  have hD : D∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
    SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e true 0 c hc WF
  have hv : ∀i,WF (v i)=-WF i :=
    ScalarLabelZeroFieldGraphR8.transferred_reverse L p (inverseFrobenius F L) d n lam c.val hc z.val hgraph idx
  have he := SourceSpecialWordMatrixR8.Unitary.specialLeft_embedding F L p d n lam hn hLang K hquad e true 0 c hc
  have hz : StandardUnitaryMatrixActionsR7.matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) true=
      GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) L := by
    change (GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) L)*MatrixPrimeFrobeniusR6.coefficientFrobenius (Fin n) L p 0=_
    rw [MatrixPrimeFrobeniusR6.coefficient_zero,mul_one]
  rw [hz] at he
  have he' : unitEmbedding e.toRingHom (t).left.val=H*D*MatrixPermutationConjugationR3.permutationUnit L v*
      (GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) L H)⁻¹ := he
  rw [graph_action,he']
  exact SpecialLinearStrictSchemeNormalizerR8.conjugated_graph_mem L (Fin n) WF H ⟨D,hD⟩ v hv

theorem normalizes (b : B00) : schemeAct b∈normalizer (inclusion F L d n lam hn hLang z hgraph) := by
  apply SchemeGeneratedNormalizerR8.generated_mem (inclusion F L d n lam hn hLang z hgraph) ((LL).map reg) t schemeAct _ _ b
  · rintro _ ⟨l,hl,rfl⟩
    exact regular_normalizes F L p d n lam hn hLang K hquad e f hq z hgraph c hc ⟨l,hl⟩
  · exact graph_normalizes F L p d n lam hn hLang K hquad e f hq z hgraph c hc

def strictAction : B00→*CategoryTheory.Aut U :=
  SchemeAutomorphismRestrictionR8.action (inclusion F L d n lam hn hLang z hgraph) schemeAct
    (normalizes F L p d n lam hn hLang K hquad e f hq z hgraph c hc)

theorem strictAction_square (b : B00) :
    inclusion F L d n lam hn hLang z hgraph ≫ (schemeAct b).hom=
      (strictAction F L p d n lam hn hLang K hquad e f hq z hgraph c hc b).hom ≫ inclusion F L d n lam hn hLang z hgraph :=
  SchemeAutomorphismRestrictionR8.action_square (inclusion F L d n lam hn hLang z hgraph) schemeAct
    (normalizes F L p d n lam hn hLang K hquad e f hq z hgraph c hc) b

end Feit.SourceUnitaryB00StrictSchemeR8
