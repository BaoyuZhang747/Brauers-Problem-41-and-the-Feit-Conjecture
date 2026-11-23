import Feit.SourceUnitaryMixedPairedLowerActionsR7
import Feit.SourceUnitaryOrbitPairedLowerActionsR7
import Feit.SourceUnitaryLangWordR7
import Feit.StandardUnitaryOuterFactorsR7
import Feit.SourceOptionalWordMatrixR8

/-! The constructed SAME-h source word is the literal original standard
word times a proved rational inner correction. Whole-word fixedness transfers
to the actual ambient compensator; no lower-subgroup membership is claimed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWholeWordRecognitionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryConcretePrimalR7 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 SourceOptionalWordMatrixR8
open ClassicalBlockRationalDLInterfaceR7 MatrixPermutationConjugationR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (inverseFrobenius F L) d n lam x)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "V" => ScalarLabelOptionalFieldR7.index L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc
local notation "v" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc

def inner : standardGU F K hquad n :=
  SourceUnitaryLangWordR7.innerElement F L d n lam hn hLang K hquad e V
    (SourceUnitaryOrbitPairedActionR7.index_commute F L p d n lam b k c hc).symm
    (iterateFrobeniusEquiv L p k) b

theorem inner_embedding :
    unitEmbedding e.toRingHom (inner F L p d n lam hn b k c hc hLang K hquad e).val=H*permutationUnit L v*(matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ := by
  have hp := SourceUnitaryLangWordR7.innerElement_embedding F L d n lam hn hLang K hquad e V
    (SourceUnitaryOrbitPairedActionR7.index_commute F L p d n lam b k c hc).symm
    (iterateFrobeniusEquiv L p k) b
  rw [SourceUnitaryFixedReindexR6.reindexGL,SourceStandardFrobeniusIndexR7.reindex_permutationUnit] at hp
  exact hp

variable (tau : K≃+*K)
  (hs : ∀x,iterateFrobeniusEquiv L p k (e x)=
    e (tau x))

include hs in
theorem inner_action_matrix (x : GeneralLinearGroup (Fin n) L) (y : standardSU F K hquad n)
    (hy : unitEmbedding e.toRingHom (y.val)=H*x*H⁻¹) :
    unitEmbedding e.toRingHom (Subtype.val
      ((StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (inner F L p d n lam hn b k c hc hLang K hquad e)*SourceOptionalWordActionR8.unitary F K hquad n b tau) y))=
      H*WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L v b (iterateFrobeniusEquiv L p k) x*H⁻¹ := by
  change unitEmbedding e.toRingHom
    ((inner F L p d n lam hn b k c hc hLang K hquad e).val*
      (SourceOptionalWordActionR8.unitary F K hquad n b tau y).val*
        (inner F L p d n lam hn b k c hc hLang K hquad e).val⁻¹)=_
  rw [map_mul,map_mul,map_inv]
  have he := StandardUnitaryMatrixActionsR7.embedding_action L F n K hquad e
    (iterateFrobeniusEquiv L p k) tau hs b (toGU F K hquad n y)
  rw [SourceOptionalWordActionR8.unitary_toGU] at he
  change unitEmbedding e.toRingHom (SourceOptionalWordActionR8.unitary F K hquad n b tau y).val=
    matrixAction L (iterateFrobeniusEquiv L p k) b (unitEmbedding e.toRingHom y.val) at he
  rw [he,inner_embedding,hy,ambient_eq]
  exact conjugator_action H (permutationUnit L v) (matrixAction L (iterateFrobeniusEquiv L p k) b) x

include hs in
theorem orbit_recognition :
    SourceUnitaryOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang K hquad e=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (inner F L p d n lam hn b k c hc hLang K hquad e)*SourceOptionalWordActionR8.unitary F K hquad n b tau := by
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (standardEquiv F L d n lam hn (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) (SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam) hLang K hquad e).surjective y
  apply Subtype.ext
  apply unitEmbedding_injective e.toRingHom
  exact (SourceUnitaryOrbitPairedLowerActionsR7.standard_matrix F L p d n lam hn b k c hc hLang K hquad e x).trans
    (inner_action_matrix F L p d n lam hn b k c hc hLang K hquad e tau hs x.val _
      (standard_embedding F L d n lam hn (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) (SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam) hLang K hquad e x)).symm

include hs in
theorem orbit_compensated (g : standardGU F K hquad n) :
    StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g*(inner F L p d n lam hn b k c hc hLang K hquad e)⁻¹)*
      (SourceUnitaryOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang K hquad e)=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g)*SourceOptionalWordActionR8.unitary F K hquad n b tau := by
  rw [orbit_recognition F L p d n lam hn b k c hc hLang K hquad e tau hs]
  exact compensate (StandardUnitaryOuterFactorsR7.conjugationHom F K hquad n) g (inner F L p d n lam hn b k c hc hLang K hquad e) (SourceOptionalWordActionR8.unitary F K hquad n b tau)

include hs in
theorem orbit_fixed (g : standardGU F K hquad n) (chi : Irr (standardSU F K hquad n))
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g)*SourceOptionalWordActionR8.unitary F K hquad n b tau) chi=chi) :
    Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g*(inner F L p d n lam hn b k c hc hLang K hquad e)⁻¹)*
      (SourceUnitaryOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang K hquad e)) chi=chi := by
  rw [orbit_compensated F L p d n lam hn b k c hc hLang K hquad e tau hs g]
  exact hfix

include hs in
theorem mixed_recognition (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x) :
    SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad e=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (inner F L p d n lam hn b k c hc hLang K hquad e)*SourceOptionalWordActionR8.unitary F K hquad n b tau := by
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (standardEquiv F L d n lam hn (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) (SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph) hLang K hquad e).surjective y
  apply Subtype.ext
  apply unitEmbedding_injective e.toRingHom
  exact (SourceUnitaryMixedPairedLowerActionsR7.standard_matrix F L p d n lam hn z hgraph b k c hc hLang K hquad e x).trans
    (inner_action_matrix F L p d n lam hn b k c hc hLang K hquad e tau hs x.val _
      (standard_embedding F L d n lam hn (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) (SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph) hLang K hquad e x)).symm

include hs in
theorem mixed_compensated (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x) (g : standardGU F K hquad n) :
    StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g*(inner F L p d n lam hn b k c hc hLang K hquad e)⁻¹)*
      (SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad e)=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g)*SourceOptionalWordActionR8.unitary F K hquad n b tau := by
  rw [mixed_recognition F L p d n lam hn b k c hc hLang K hquad e tau hs z hgraph]
  exact compensate (StandardUnitaryOuterFactorsR7.conjugationHom F K hquad n) g (inner F L p d n lam hn b k c hc hLang K hquad e) (SourceOptionalWordActionR8.unitary F K hquad n b tau)

include hs in
theorem mixed_fixed (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x) (g : standardGU F K hquad n) (chi : Irr (standardSU F K hquad n))
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g)*SourceOptionalWordActionR8.unitary F K hquad n b tau) chi=chi) :
    Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g*(inner F L p d n lam hn b k c hc hLang K hquad e)⁻¹)*
      (SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad e)) chi=chi := by
  rw [mixed_compensated F L p d n lam hn b k c hc hLang K hquad e tau hs z hgraph g]
  exact hfix

end Feit.SourceUnitaryWholeWordRecognitionR8
