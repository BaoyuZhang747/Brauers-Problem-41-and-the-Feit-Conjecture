import Feit.SourceParameterReindexR7
import Feit.SourceStandardFrobeniusIndexR7
import Feit.SourceUnitaryCentralizerLangR7

/-! The SAME original Unitary source parameter, transported by the constructed
block reversal into the inverse-permutation dual Frobenius coordinates.
All-orbit and all-pair containment use the proved original FULL centralizer;
there is no supplied source containment, chosen Lang solution, or DL input. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryInverseDualParameterR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open GeneralLinearWeightCentralizerR6 WeightCentralizerSemilinearR6
open WeightCentralizerFrobeniusPowerR6 FiniteFieldFixedMatricesR3
open SourceUnitaryFixedReindexR6 SourceUnitaryFrobeniusCentralizerR6
open BlockReversalMatrixTransportR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "E" => SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam
local notation "e" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
local notation "a" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "s₀" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam

def weights (w : S → ℤ) : Fin n → ℤ := w ∘ (a).symm

def reversal (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) : Equiv.Perm (Fin n) :=
  WeightBlockReversalR7.reversal (Fin n) (weights F L d n lam w) e
    (SourceStandardFrobeniusIndexR7.transfer_fibers a E w hw)

theorem reversal_conjugates (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) :
    reversal F L d n lam w hw * e * (reversal F L d n lam w hw)⁻¹=e⁻¹ :=
  WeightBlockReversalR7.reversal_conjugates _ _ _ _

theorem reversal_fibers (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) (i j : Fin n) :
    weights F L d n lam w (reversal F L d n lam w hw i)=
      weights F L d n lam w (reversal F L d n lam w hw j) ↔
      weights F L d n lam w i=weights F L d n lam w j :=
  WeightBlockReversalR7.reversal_fibers _ _ _ _ i j

def primalMatrix : GeneralLinearGroup (Fin n) L := reindexGL F L d n lam s₀

def dualMatrix (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) :
    GeneralLinearGroup (Fin n) L :=
  reindex (Fin n) L (reversal F L d n lam w hw) (primalMatrix F L d n lam)

def parameter (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) :
    ProjGenLinGroup (Fin n) L := ProjGenLinGroup.mk (dualMatrix F L d n lam w hw)

theorem primal_fixed : ambient (Fin n) L e true (qFrobeniusEquiv F L)
    (primalMatrix F L d n lam)=primalMatrix F L d n lam := by
  have h := congrArg (reindexGL F L d n lam) (corrected_source_matrix F L d n lam)
  rw [reindexGL_corrected,InnerTwistFixedCoordinatesR6.innerTwist_apply,
    StandardUnitaryFixedPointsR6.standardF_apply] at h
  change permutation F L d n lam * MatrixGraphFrobeniusR3.inverseTranspose (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L) (primalMatrix F L d n lam)) *
    (permutation F L d n lam)⁻¹=primalMatrix F L d n lam at h
  rw [SourceStandardFrobeniusIndexR7.Unitary.permutation_eq] at h
  change reindex (Fin n) L e (MatrixGraphFrobeniusR3.inverseTranspose (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L) (primalMatrix F L d n lam)))=_
  rw [reindex_conjugation]
  exact h

theorem dual_fixed (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) :
    ambient (Fin n) L (e).symm true (qFrobeniusEquiv F L) (dualMatrix F L d n lam w hw)=
      dualMatrix F L d n lam w hw :=
  (fixed_iff (Fin n) L e (reversal F L d n lam w hw)
    (reversal_conjugates F L d n lam w hw) true (qFrobeniusEquiv F L)
    (primalMatrix F L d n lam)).mpr (primal_fixed F L d n lam)

theorem parameter_fixed (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) :
    ProjectiveMatrixFrobeniusR7.action (Fin n) L (e).symm true (qFrobeniusEquiv F L)
      (parameter F L d n lam w hw)=parameter F L d n lam w hw := by
  rw [parameter,ProjectiveMatrixFrobeniusR7.action_mk,dual_fixed]

theorem primal_diagonal : primalMatrix F L d n lam=
    ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
      (eigenvalue L (inverseFrobenius F L) d n lam ∘ (a).symm) :=
  SourceParameterReindexR7.diagonal S (Fin n) L a (eigenvalue L (inverseFrobenius F L) d n lam)

theorem dual_diagonal (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j) :
    dualMatrix F L d n lam w hw=ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
      (eigenvalue L (inverseFrobenius F L) d n lam ∘ (a).symm ∘ (reversal F L d n lam w hw).symm) := by
  rw [dualMatrix,primal_diagonal]
  exact SourceParameterReindexR7.diagonal (Fin n) (Fin n) L
    (reversal F L d n lam w hw) (eigenvalue L (inverseFrobenius F L) d n lam ∘ (a).symm)

theorem dual_baseChange (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j)
    (A : Type*) [CommRing A] (f : L →+* A) :
    GeneralLinearGroup.map f (dualMatrix F L d n lam w hw)=
      MatrixPermutationConjugationR3.permutationUnit A (reversal F L d n lam w hw) *
        GeneralLinearGroup.map f (primalMatrix F L d n lam) *
        (MatrixPermutationConjugationR3.permutationUnit A (reversal F L d n lam w hw))⁻¹ := by
  rw [dualMatrix,reindex_naturality,reindex_conjugation]

theorem parameter_full_contained (w : S → ℤ) (hw : ∀ i j,w (E i)=w (E j) ↔w i=w j)
    (hs : FullProjectiveCentralizerR6.fullCentralizer L S s₀≤centralizer S w L)
    (x : ProjGenLinGroup (Fin n) L) (hx : Commute x (parameter F L d n lam w hw)) :
    x∈(centralizer (Fin n) (weights F L d n lam w) L).map ProjGenLinGroup.mk := by
  have h0 := SourceParameterReindexR7.projective_full_contained S (Fin n) L a w s₀ hs
  have h1 := (BlockReversalProjectiveTransportR7.full_centralizer_contained_iff
    (Fin n) L (weights F L d n lam w) (reversal F L d n lam w hw)
    (reversal_fibers F L d n lam w hw) (ProjGenLinGroup.mk (primalMatrix F L d n lam))).mpr h0
  apply h1 x
  simpa only [BlockReversalProjectiveTransportR7.projective_mk,parameter,dualMatrix] using hx

theorem orbit_full_contained (x : ProjGenLinGroup (Fin n) L)
    (hx : Commute x (parameter F L d n lam
      (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam)
      (SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam))) :
    x∈(centralizer (Fin n) (weights F L d n lam
      (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam)) L).map ProjGenLinGroup.mk :=
  parameter_full_contained F L d n lam _ _
    (ScalarLabelOrbitWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam) x hx

theorem graph_full_contained (z : Lˣ)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
    (x : ProjGenLinGroup (Fin n) L)
    (hx : Commute x (parameter F L d n lam
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z hgraph)
      (SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z hgraph))) :
    x∈(centralizer (Fin n) (weights F L d n lam
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z hgraph)) L).map ProjGenLinGroup.mk :=
  parameter_full_contained F L d n lam _ _
    (ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam z hgraph) x hx

end Feit.SourceUnitaryInverseDualParameterR7
