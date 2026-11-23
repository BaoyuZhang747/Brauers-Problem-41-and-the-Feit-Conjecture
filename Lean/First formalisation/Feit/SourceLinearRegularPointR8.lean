import Feit.SourceLinearRegularSourceWordR8
import Feit.StandardLinearRegularMatrixR8

/-! Every literal source-word generator fixes the SAME original projective
source point under the genuine regular semilinear extension. This is the
primal matrix square, not a reflected-dual series conjugacy assertion. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRegularPointR8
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
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang
local notation "s0" => SourceLinearInverseDualParameterR7.primalMatrix F L d n lam

section Word
variable (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "v" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "sw" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang
theorem sourceWord_matrix (x : GeneralLinearGroup (Fin n) L) (y : GeneralLinearGroup (Fin n) F)
    (hy : unitEmbedding (algebraMap F L) y=H*x*H⁻¹) :
    unitEmbedding (algebraMap F L) (StandardLinearRegularMatrixR8.regularGAction F n p sw y)=
      H*WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L v b (iterateFrobeniusEquiv L p k) x*H⁻¹ := by
  rw [SourceLinearRegularSourceWordR8.sourceWord,StandardLinearRegularMatrixR8.word_matrix]
  rw [map_mul,map_mul,map_inv]
  have he := MatrixGraphFieldWordR7.word_embedding (Fin n) L F (algebraMap F L) b
    (SourceOptionalWordActionR8.linearPrimeRing F p k) (iterateFrobeniusEquiv L p k)
    (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k) y
  change unitEmbedding (algebraMap F L) (matrixAction F (SourceOptionalWordActionR8.linearPrimeRing F p k) b y)=
    matrixAction L (iterateFrobeniusEquiv L p k) b (unitEmbedding (algebraMap F L) y) at he
  rw [he,SourceLinearWholeWordRecognitionR8.inner_embedding,hy,ambient_eq]
  exact conjugator_action H (permutationUnit L v) (matrixAction L (iterateFrobeniusEquiv L p k) b) x
theorem sourceWord_projective :
    StandardLinearRegularMatrixR8.projectiveAction F n p sw (ProjGenLinGroup.mk s)=
      ProjGenLinGroup.mk s := by
  rw [StandardLinearRegularMatrixR8.projective_mk]
  apply RegularMatrixExtensionActionR8.projective_reflect (Fin n) F L
    (unitEmbedding (algebraMap F L)) (unitEmbedding_injective (algebraMap F L))
  have hs : unitEmbedding (algebraMap F L) s=H*s0*H⁻¹ :=
    SourceLinearLangChoiceR6.sourcePoint_embedding F L d n lam hn hLang
  have hm := sourceWord_matrix F L p d n lam hn hLang b k c hc s0 s hs
  have hp := SourceLinearOrbitPairedActionR7.projective_fixed F L p d n lam b k c hc
  rw [ProjectiveMatrixFrobeniusR7.action_mk] at hp
  calc
    _=ProjGenLinGroup.mk H*ProjGenLinGroup.mk
        (WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L v b (iterateFrobeniusEquiv L p k) s0)*
          (ProjGenLinGroup.mk H)⁻¹ := by rw [hm,map_mul,map_mul,map_inv]
    _=ProjGenLinGroup.mk H*ProjGenLinGroup.mk s0*(ProjGenLinGroup.mk H)⁻¹ :=
      congrArg (fun t=>ProjGenLinGroup.mk H*t*(ProjGenLinGroup.mk H)⁻¹) hp
    _=ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) s) := by rw [hs,map_mul,map_mul,map_inv]
end Word

variable (b1 : Bool) (k1 : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L b1 (iterateFrobeniusEquiv L p k1) x)=weight L (scalarFrobenius F L) d n lam x)
variable (b2 : Bool) (k2 : ℕ) (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L b2 (iterateFrobeniusEquiv L p k2) x)=weight L (scalarFrobenius F L) d n lam x)
theorem closure_pair_sourceWord (x : StandardLinearRegularExtensionR8.Extension F n p)
    (hx : x∈Subgroup.closure ({SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b1 k1 c1 hc1 hLang,
      SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b2 k2 c2 hc2 hLang}:Set (StandardLinearRegularExtensionR8.Extension F n p))) :
    StandardLinearRegularMatrixR8.projectiveAction F n p x (ProjGenLinGroup.mk s)=
      ProjGenLinGroup.mk s :=
  RegularMatrixExtensionActionR8.closure_pair_fixed
    (StandardLinearRegularMatrixR8.projectiveAction F n p) (ProjGenLinGroup.mk s) _ _
    (sourceWord_projective F L p d n lam hn hLang b1 k1 c1 hc1)
    (sourceWord_projective F L p d n lam hn hLang b2 k2 c2 hc2) x hx

end Feit.SourceLinearRegularPointR8
