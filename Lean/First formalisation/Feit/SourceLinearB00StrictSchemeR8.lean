import Feit.SourceLinearB00AlgebraicActionR8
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
namespace Feit.SourceLinearB00StrictSchemeR8
open SchemeAutomorphismNormalizerR8 SpecialLinearInnerGraphSchemeR8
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

local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "schemeAct" => SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c hc

theorem regular_action (l : LL) :
    schemeAct (SourceLinearB00AlgebraicActionR8.regularElement F L p d n lam hn hLang W c hc l)=
      innerHom L (Fin n) (unitEmbedding (algebraMap F L) l.val) := by
  rw [SourceB00SchemeActionR8.Linear.action_element]
  change (innerHom L (Fin n) (unitEmbedding (algebraMap F L) l.val)) * graphHom L (Fin n) 1=_
  rw [map_one,mul_one]

theorem graph_action : schemeAct tt=innerHom L (Fin n) (unitEmbedding (algebraMap F L) (t).left)*graphAut L (Fin n) := by
  rw [SourceB00SchemeActionR8.Linear.action_element]
  change (innerHom L (Fin n) (unitEmbedding (algebraMap F L) (t).left)) * graphHom L (Fin n) (Multiplicative.ofAdd (1:ZMod 2))=_
  change (innerHom L (Fin n) (unitEmbedding (algebraMap F L) (t).left)) *
    (if Multiplicative.ofAdd (1:ZMod 2)=1 then 1 else graphAut L (Fin n))=_
  rw [if_neg (by decide)]

def inclusion : U ⟶ G := SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF H

local instance inclusionMono : Mono (inclusion F L d n lam hn hLang z hgraph) :=
  SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion_mono L (Fin n) WF H

theorem regular_normalizes (l : LL) :
    schemeAct (SourceLinearB00AlgebraicActionR8.regularElement F L p d n lam hn hLang W c hc l)∈
      normalizer (inclusion F L d n lam hn hLang z hgraph) := by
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
  rw [regular_action,he]
  exact SpecialLinearStrictSchemeNormalizerR8.conjugated_inner_mem L (Fin n) WF H ⟨C,hC⟩

theorem graph_normalizes : schemeAct tt∈normalizer (inclusion F L d n lam hn hLang z hgraph) := by
  let v := SourceLinearOrbitPairedActionR7.permutation F L p d n lam true 0 c hc
  let D := SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang true 0 c hc
  have hD : D∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L :=
    SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang true 0 c hc WF
  have hv : ∀i,WF (v i)=-WF i :=
    ScalarLabelZeroFieldGraphR8.transferred_reverse L p (scalarFrobenius F L) d n lam c.val hc z.val hgraph idx
  have he := SourceSpecialWordMatrixR8.Linear.specialLeft_embedding F L p d n lam hn hLang true 0 c hc
  have hz : StandardUnitaryMatrixActionsR7.matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p 0) true=
      GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) L := by
    change (GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) L)*MatrixPrimeFrobeniusR6.coefficientFrobenius (Fin n) L p 0=_
    rw [MatrixPrimeFrobeniusR6.coefficient_zero,mul_one]
  rw [hz] at he
  have he' : unitEmbedding (algebraMap F L) (t).left=H*D*MatrixPermutationConjugationR3.permutationUnit L v*
      (GeneralLinearCorrectedGraphR6.inverseTranspose (Fin n) L H)⁻¹ := he
  rw [graph_action,he']
  exact SpecialLinearStrictSchemeNormalizerR8.conjugated_graph_mem L (Fin n) WF H ⟨D,hD⟩ v hv

theorem normalizes (b : B00) : schemeAct b∈normalizer (inclusion F L d n lam hn hLang z hgraph) := by
  apply SchemeGeneratedNormalizerR8.generated_mem (inclusion F L d n lam hn hLang z hgraph) ((LL).map reg) t schemeAct _ _ b
  · rintro _ ⟨l,hl,rfl⟩
    exact regular_normalizes F L p d n lam hn hLang z hgraph c hc ⟨l,hl⟩
  · exact graph_normalizes F L p d n lam hn hLang z hgraph c hc

def strictAction : B00→*CategoryTheory.Aut U :=
  SchemeAutomorphismRestrictionR8.action (inclusion F L d n lam hn hLang z hgraph) schemeAct
    (normalizes F L p d n lam hn hLang z hgraph c hc)

theorem strictAction_square (b : B00) :
    inclusion F L d n lam hn hLang z hgraph ≫ (schemeAct b).hom=
      (strictAction F L p d n lam hn hLang z hgraph c hc b).hom ≫ inclusion F L d n lam hn hLang z hgraph :=
  SchemeAutomorphismRestrictionR8.action_square (inclusion F L d n lam hn hLang z hgraph) schemeAct
    (normalizes F L p d n lam hn hLang z hgraph c hc) b

end Feit.SourceLinearB00StrictSchemeR8
