import Feit.SourceLinearMixedPairedLowerActionsR7
import Feit.SourceLinearOrbitPairedLowerActionsR7
import Feit.SourceLinearCorrectedWordR7
import Feit.StandardLinearOuterFactorsR7
import Feit.SourceOptionalWordMatrixR8

/-! The constructed SAME-h source word is the literal original standard
word times a proved rational inner correction. Whole-word fixedness transfers
to the actual ambient compensator; no lower-subgroup membership is claimed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearWholeWordRecognitionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceLinearConcretePrimalR7 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 SourceOptionalWordMatrixR8
open ClassicalBlockRationalDLInterfaceR7 MatrixPermutationConjugationR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (scalarFrobenius F L) d n lam x)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "V" => ScalarLabelOptionalFieldR7.index L (scalarFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc
local notation "v" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc

def inner : GeneralLinearGroup (Fin n) F :=
  SourceLinearCorrectedWordR7.finiteConjugator F L d n lam hn hLang V
    (fun x => congrArg (fun q => q x) (SourceLinearOrbitPairedActionR7.index_commute F L p d n lam b k c hc).symm.eq)
    b (iterateFrobeniusEquiv L p k)

theorem inner_embedding :
    unitEmbedding (algebraMap F L) (inner F L p d n lam hn b k c hc hLang)=H*permutationUnit L v*(matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ := by
  have hp := SourceLinearCorrectedWordR7.finiteConjugator_embedding F L d n lam hn hLang V
    (fun x => congrArg (fun q => q x) (SourceLinearOrbitPairedActionR7.index_commute F L p d n lam b k c hc).symm.eq)
    b (iterateFrobeniusEquiv L p k)
  rw [SourceLinearCorrectedWordR7.correctionMatrix,SourceLinearFixedReindexR6.reindexGL,
    SourceStandardFrobeniusIndexR7.reindex_permutationUnit] at hp
  exact hp

variable (tau : F≃+*F)
  (hs : ∀x,iterateFrobeniusEquiv L p k (algebraMap F L x)=
    algebraMap F L (tau x))

include hs in
theorem inner_action_matrix (x : GeneralLinearGroup (Fin n) L) (y : SpecialLinearGroup (Fin n) F)
    (hy : unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL y)=H*x*H⁻¹) :
    unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL
      ((LinearMatrixConjugationR3.specialLinear (inner F L p d n lam hn b k c hc hLang)*SourceOptionalWordActionR8.linear F n b tau) y))=
      H*WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L v b (iterateFrobeniusEquiv L p k) x*H⁻¹ := by
  change unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL
    (LinearMatrixConjugationR3.specialLinear (inner F L p d n lam hn b k c hc hLang)
      (SourceOptionalWordActionR8.linear F n b tau y)))=_
  rw [LinearMatrixConjugationR3.toGL_specialLinear,map_mul,map_mul,map_inv,
    ←SourceOptionalWordActionR8.linear_toGL]
  have he := MatrixGraphFieldWordR7.word_embedding (Fin n) L F (algebraMap F L) b tau
    (iterateFrobeniusEquiv L p k) hs (SpecialLinearGroup.toGL y)
  change unitEmbedding (algebraMap F L) (matrixAction F tau b (SpecialLinearGroup.toGL y))=
    matrixAction L (iterateFrobeniusEquiv L p k) b (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL y)) at he
  rw [he,inner_embedding,hy,ambient_eq]
  exact conjugator_action H (permutationUnit L v) (matrixAction L (iterateFrobeniusEquiv L p k) b) x

include hs in
theorem orbit_recognition :
    SourceLinearOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang=LinearMatrixConjugationR3.specialLinear (inner F L p d n lam hn b k c hc hLang)*SourceOptionalWordActionR8.linear F n b tau := by
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (standardEquiv F L d n lam hn (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) (SourceLinearCentralizerLangR7.orbit_fibers F L d n lam) hLang).surjective y
  apply SpecialLinearGroup.toGL_injective
  apply unitEmbedding_injective (algebraMap F L)
  exact (SourceLinearOrbitPairedLowerActionsR7.standard_matrix F L p d n lam hn b k c hc hLang x).trans
    (inner_action_matrix F L p d n lam hn b k c hc hLang tau hs x.val _
      (standard_embedding F L d n lam hn (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) (SourceLinearCentralizerLangR7.orbit_fibers F L d n lam) hLang x)).symm

include hs in
theorem orbit_compensated (g : GeneralLinearGroup (Fin n) F) :
    LinearMatrixConjugationR3.specialLinear (g*(inner F L p d n lam hn b k c hc hLang)⁻¹)*
      (SourceLinearOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang)=LinearMatrixConjugationR3.specialLinear (g)*SourceOptionalWordActionR8.linear F n b tau := by
  rw [orbit_recognition F L p d n lam hn b k c hc hLang tau hs]
  exact compensate (StandardLinearOuterFactorsR7.conjugationHom F (Fin n)) g (inner F L p d n lam hn b k c hc hLang) (SourceOptionalWordActionR8.linear F n b tau)

include hs in
theorem orbit_fixed (g : GeneralLinearGroup (Fin n) F) (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear (g)*SourceOptionalWordActionR8.linear F n b tau) chi=chi) :
    Irr.automorphism (LinearMatrixConjugationR3.specialLinear (g*(inner F L p d n lam hn b k c hc hLang)⁻¹)*
      (SourceLinearOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang)) chi=chi := by
  rw [orbit_compensated F L p d n lam hn b k c hc hLang tau hs g]
  exact hfix

include hs in
theorem mixed_recognition (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x) :
    SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang=LinearMatrixConjugationR3.specialLinear (inner F L p d n lam hn b k c hc hLang)*SourceOptionalWordActionR8.linear F n b tau := by
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (standardEquiv F L d n lam hn (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) (SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph) hLang).surjective y
  apply SpecialLinearGroup.toGL_injective
  apply unitEmbedding_injective (algebraMap F L)
  exact (SourceLinearMixedPairedLowerActionsR7.standard_matrix F L p d n lam hn z hgraph b k c hc hLang x).trans
    (inner_action_matrix F L p d n lam hn b k c hc hLang tau hs x.val _
      (standard_embedding F L d n lam hn (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) (SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph) hLang x)).symm

include hs in
theorem mixed_compensated (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x) (g : GeneralLinearGroup (Fin n) F) :
    LinearMatrixConjugationR3.specialLinear (g*(inner F L p d n lam hn b k c hc hLang)⁻¹)*
      (SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang)=LinearMatrixConjugationR3.specialLinear (g)*SourceOptionalWordActionR8.linear F n b tau := by
  rw [mixed_recognition F L p d n lam hn b k c hc hLang tau hs z hgraph]
  exact compensate (StandardLinearOuterFactorsR7.conjugationHom F (Fin n)) g (inner F L p d n lam hn b k c hc hLang) (SourceOptionalWordActionR8.linear F n b tau)

include hs in
theorem mixed_fixed (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x) (g : GeneralLinearGroup (Fin n) F) (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear (g)*SourceOptionalWordActionR8.linear F n b tau) chi=chi) :
    Irr.automorphism (LinearMatrixConjugationR3.specialLinear (g*(inner F L p d n lam hn b k c hc hLang)⁻¹)*
      (SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang)) chi=chi := by
  rw [mixed_compensated F L p d n lam hn b k c hc hLang tau hs z hgraph g]
  exact hfix

end Feit.SourceLinearWholeWordRecognitionR8
