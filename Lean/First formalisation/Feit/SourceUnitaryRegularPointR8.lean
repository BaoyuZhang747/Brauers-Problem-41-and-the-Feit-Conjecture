import Feit.SourceUnitaryRegularSourceWordR8
import Feit.StandardUnitaryRegularMatrixR8

/-! Every literal source-word generator fixes the SAME original projective
source point under the genuine regular semilinear extension. This is the
primal matrix square, not a reflected-dual series conjugacy assertion. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRegularPointR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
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
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "s" => SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e
local notation "s0" => SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam

section Word
variable (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "v" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "sw" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang K hquad e f

include hq in
theorem sourceWord_matrix (x : GeneralLinearGroup (Fin n) L) (y : standardGU F K hquad n)
    (hy : unitEmbedding e.toRingHom y.val=H*x*H⁻¹) :
    unitEmbedding e.toRingHom (StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p sw y).val=
      H*WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L v b (iterateFrobeniusEquiv L p k) x*H⁻¹ := by
  rw [SourceUnitaryRegularSourceWordR8.sourceWord,StandardUnitaryRegularMatrixR8.word_matrix F K hquad n p f hq]
  change unitEmbedding e.toRingHom
    ((SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e).val*
      (groupAction F n K hquad (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) b y).val*
      (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e).val⁻¹)=_
  rw [map_mul,map_mul,map_inv,UnitaryPrimeWordEmbeddingR7.word_embedding,
    SourceUnitaryWholeWordRecognitionR8.inner_embedding,hy,ambient_eq]
  exact conjugator_action H (permutationUnit L v) (matrixAction L (iterateFrobeniusEquiv L p k) b) x

include hq in
theorem sourceWord_projective :
    StandardUnitaryRegularMatrixR8.projectiveAction F K hquad n p sw (ProjGenLinGroup.mk (s).val)=
      ProjGenLinGroup.mk (s).val := by
  rw [StandardUnitaryRegularMatrixR8.projective_mk]
  apply RegularMatrixExtensionActionR8.projective_reflect (Fin n) K L
    (unitEmbedding e.toRingHom) (unitEmbedding_injective e.toRingHom)
  have hs : unitEmbedding e.toRingHom (s).val=H*s0*H⁻¹ :=
    SourceUnitaryLangDescentR6.sourcePoint_embedding F L d n lam hn hLang K hquad e
  have hm := sourceWord_matrix F L p d n lam hn hLang K hquad e f hq b k c hc s0 s hs
  have hp := SourceUnitaryOrbitPairedActionR7.projective_fixed F L p d n lam b k c hc
  rw [ProjectiveMatrixFrobeniusR7.action_mk] at hp
  calc
    _=ProjGenLinGroup.mk H*ProjGenLinGroup.mk
        (WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L v b (iterateFrobeniusEquiv L p k) s0)*
          (ProjGenLinGroup.mk H)⁻¹ := by rw [hm,map_mul,map_mul,map_inv]
    _=ProjGenLinGroup.mk H*ProjGenLinGroup.mk s0*(ProjGenLinGroup.mk H)⁻¹ :=
      congrArg (fun t=>ProjGenLinGroup.mk H*t*(ProjGenLinGroup.mk H)⁻¹) hp
    _=ProjGenLinGroup.mk (unitEmbedding e.toRingHom (s).val) := by rw [hs,map_mul,map_mul,map_inv]
end Word

variable (b1 : Bool) (k1 : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L b1 (iterateFrobeniusEquiv L p k1) x)=weight L (inverseFrobenius F L) d n lam x)
variable (b2 : Bool) (k2 : ℕ) (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L b2 (iterateFrobeniusEquiv L p k2) x)=weight L (inverseFrobenius F L) d n lam x)

include hq in
theorem closure_pair_sourceWord (x : StandardUnitaryRegularExtensionR8.Extension F K hquad n p)
    (hx : x∈Subgroup.closure ({SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b1 k1 c1 hc1 hLang K hquad e f,
      SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b2 k2 c2 hc2 hLang K hquad e f}:Set (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))) :
    StandardUnitaryRegularMatrixR8.projectiveAction F K hquad n p x (ProjGenLinGroup.mk (s).val)=
      ProjGenLinGroup.mk (s).val :=
  RegularMatrixExtensionActionR8.closure_pair_fixed
    (StandardUnitaryRegularMatrixR8.projectiveAction F K hquad n p) (ProjGenLinGroup.mk (s).val) _ _
    (sourceWord_projective F L p d n lam hn hLang K hquad e f hq b1 k1 c1 hc1)
    (sourceWord_projective F L p d n lam hn hLang K hquad e f hq b2 k2 c2 hc2) x hx

end Feit.SourceUnitaryRegularPointR8
