import Feit.SourceConjugateAllPairDefectsR7
import Feit.SourceAllPairActionRestrictionR7

/-! The original Frobenius is retained in the algebraic semidirect extension.
It preserves the SAME all-pair image, and its full commutator with any actual
scalar-stabilizing corrected word lies in that image. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceAllPairFrobeniusDefectsR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3 StandardUnitaryMatrixActionsR7
open WeightCentralizerFixedDeterminantR7 ProjectiveCorrectedWordDefectsR7

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (a*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "S" => coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph) h
local notation "F0" => FiniteClassicalLangStatementR6.linearFrobenius F L n

private theorem frobenius_action : F0=matrixAction L (I:=Fin n) (qFrobeniusEquiv F L) false := by
  rfl

theorem preserves_image (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam) (x : GeneralLinearGroup (Fin n) L) : F0 x∈M ↔ x∈M := by
  have hfixed := SourceConjugateNormDefectR7.Linear.coordinate_source_fixed F L d n lam h hEquation
  have hs : (MulAut.conj (1:GeneralLinearGroup (Fin n) L)*matrixAction L (I:=Fin n) (qFrobeniusEquiv F L) false) S=
      GeneralLinearGroup.scalar _ (1:Lˣ)*S := by
    rw [←frobenius_action F L n,map_one,one_mul,map_one,one_mul]
    exact hfixed
  have hh := ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (scalarFrobenius F L) d n lam a hgraph (Fin n)
    (SourceLinearFixedReindexR6.indexEquiv F L d n lam) h (qFrobeniusEquiv F L) false 1 1 hs x
  rw [←frobenius_action F L n,map_one,one_mul] at hh
  exact hh

theorem commutator_mem (hEquation : h⁻¹*(FiniteClassicalLangStatementR6.linearFrobenius F L n) h=SourceLinearFixedReindexR6.permutation F L d n lam) (sigma : L≃+*L) (b : Bool)
    (y : SpecialLinearGroup (Fin n) L) (c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) S=
      GeneralLinearGroup.scalar _ c*S) :
    SpecialLinearGroup.toGL y*(F0 (SpecialLinearGroup.toGL y))⁻¹∈M := by
  have hfixed := SourceConjugateNormDefectR7.Linear.coordinate_source_fixed F L d n lam h hEquation
  have hc : Commute (matrixAction L (I:=Fin n) sigma b) F0 := by
    cases b <;> apply MulEquiv.ext <;> intro x <;> apply Units.ext <;> ext i j
    · change sigma (qFrobeniusEquiv F L (x.val i j))=qFrobeniusEquiv F L (sigma (x.val i j))
      rw [qFrobeniusEquiv_apply,qFrobeniusEquiv_apply,map_pow]
    · change sigma (qFrobeniusEquiv F L (x.inv j i))=qFrobeniusEquiv F L (sigma (x.inv j i))
      rw [qFrobeniusEquiv_apply,qFrobeniusEquiv_apply,map_pow]
  have hz : (MulAut.conj (1:GeneralLinearGroup (Fin n) L)*F0) S=GeneralLinearGroup.scalar _ (1:Lˣ)*S := by
    rw [map_one,one_mul,map_one,one_mul]
    exact hfixed
  have hscalar : ∀c,F0 (GeneralLinearGroup.scalar (Fin n) c)=
      GeneralLinearGroup.scalar _ (scalarAction L false (qFrobeniusEquiv F L) c) := by
    intro c
    rw [frobenius_action F L n]
    exact MatrixGraphFieldScalarR7.action_scalar (Fin n) L _ _ c
  have hdet : ∀x,GeneralLinearGroup.det (F0 x)=
      scalarAction L false (qFrobeniusEquiv F L) (GeneralLinearGroup.det x) := by
    intro x
    rw [frobenius_action F L n]
    exact MatrixGraphFieldScalarR7.action_det (Fin n) L _ _ x
  have hs := ProjectiveCorrectedWordDefectsR7.commutator_scalar (Fin n) L
    (matrixAction L (I:=Fin n) sigma b) F0 (scalarAction L b sigma)
    (scalarAction L false (qFrobeniusEquiv F L))
    (MatrixGraphFieldScalarR7.action_scalar (Fin n) L sigma b) hscalar hc
    S (SpecialLinearGroup.toGL y) 1 c 1 hy hz
  have hd := ProjectiveCorrectedWordSpecialR7.commutator_det (Fin n) L
    (matrixAction L (I:=Fin n) sigma b) F0 (scalarAction L b sigma)
    (scalarAction L false (qFrobeniusEquiv F L))
    (MatrixGraphFieldScalarR7.action_det (Fin n) L sigma b) hdet y 1
  apply SourceConjugateAllPairImageR7.Linear.mem_of_scalar F L d n lam h a hgraph _ _
  · simpa only [map_one,mul_one,one_mul] using hs
  · simpa only [map_one,mul_one,one_mul] using hd
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (a*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "S" => coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)
local notation "M" => image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph) h
local notation "F0" => StandardUnitaryFixedPointsR6.standardF F L n

private theorem frobenius_action : F0=matrixAction L (I:=Fin n) (qFrobeniusEquiv F L) true := by
  apply MulEquiv.ext
  intro x
  exact StandardUnitaryFixedPointsR6.standardF_apply F L n x

theorem preserves_image (hEquation : h⁻¹*(StandardUnitaryFixedPointsR6.standardF F L n) h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (x : GeneralLinearGroup (Fin n) L) : F0 x∈M ↔ x∈M := by
  have hfixed := SourceConjugateNormDefectR7.Unitary.coordinate_source_fixed F L d n lam h hEquation
  have hs : (MulAut.conj (1:GeneralLinearGroup (Fin n) L)*matrixAction L (I:=Fin n) (qFrobeniusEquiv F L) true) S=
      GeneralLinearGroup.scalar _ (1:Lˣ)*S := by
    rw [←frobenius_action F L n,map_one,one_mul,map_one,one_mul]
    exact hfixed
  have hh := ScalarLabelAllPairConjugateRestrictionR7.preserves_image L (inverseFrobenius F L) d n lam a hgraph (Fin n)
    (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) h (qFrobeniusEquiv F L) true 1 1 hs x
  rw [←frobenius_action F L n,map_one,one_mul] at hh
  exact hh

theorem commutator_mem (hEquation : h⁻¹*(StandardUnitaryFixedPointsR6.standardF F L n) h=SourceUnitaryFixedReindexR6.permutation F L d n lam) (sigma : L≃+*L) (b : Bool)
    (y : SpecialLinearGroup (Fin n) L) (c : Lˣ)
    (hy : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b) S=
      GeneralLinearGroup.scalar _ c*S) :
    SpecialLinearGroup.toGL y*(F0 (SpecialLinearGroup.toGL y))⁻¹∈M := by
  have hfixed := SourceConjugateNormDefectR7.Unitary.coordinate_source_fixed F L d n lam h hEquation
  have hc : Commute (matrixAction L (I:=Fin n) sigma b) F0 := by
    apply MulEquiv.ext
    intro x
    exact (StandardUnitaryMatrixActionsR7.standardF_action_commute L F n sigma b x).symm
  have hz : (MulAut.conj (1:GeneralLinearGroup (Fin n) L)*F0) S=GeneralLinearGroup.scalar _ (1:Lˣ)*S := by
    rw [map_one,one_mul,map_one,one_mul]
    exact hfixed
  have hscalar : ∀c,F0 (GeneralLinearGroup.scalar (Fin n) c)=
      GeneralLinearGroup.scalar _ (scalarAction L true (qFrobeniusEquiv F L) c) := by
    intro c
    rw [frobenius_action F L n]
    exact MatrixGraphFieldScalarR7.action_scalar (Fin n) L _ _ c
  have hdet : ∀x,GeneralLinearGroup.det (F0 x)=
      scalarAction L true (qFrobeniusEquiv F L) (GeneralLinearGroup.det x) := by
    intro x
    rw [frobenius_action F L n]
    exact MatrixGraphFieldScalarR7.action_det (Fin n) L _ _ x
  have hs := ProjectiveCorrectedWordDefectsR7.commutator_scalar (Fin n) L
    (matrixAction L (I:=Fin n) sigma b) F0 (scalarAction L b sigma)
    (scalarAction L true (qFrobeniusEquiv F L))
    (MatrixGraphFieldScalarR7.action_scalar (Fin n) L sigma b) hscalar hc
    S (SpecialLinearGroup.toGL y) 1 c 1 hy hz
  have hd := ProjectiveCorrectedWordSpecialR7.commutator_det (Fin n) L
    (matrixAction L (I:=Fin n) sigma b) F0 (scalarAction L b sigma)
    (scalarAction L true (qFrobeniusEquiv F L))
    (MatrixGraphFieldScalarR7.action_det (Fin n) L sigma b) hdet y 1
  apply SourceConjugateAllPairImageR7.Unitary.mem_of_scalar F L d n lam h a hgraph _ _
  · simpa only [map_one,mul_one,one_mul] using hs
  · simpa only [map_one,mul_one,one_mul] using hd
end Unitary

end Feit.SourceAllPairFrobeniusDefectsR7
