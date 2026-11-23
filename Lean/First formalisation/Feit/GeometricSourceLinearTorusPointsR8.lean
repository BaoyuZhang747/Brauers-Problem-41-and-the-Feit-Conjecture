import Feit.GeometricSourceLinearTorusPairR7
import Feit.GeometricSourceProfileRootCoordinatesR8
import Feit.ClassicalTorusCoordinatesR8

/-! Literal primal and dual points of the original finite GL profile
torus. The primal point is its original embedded determinant-one element;
the dual point uses the constructed SAME-psi profile factors and the
already proved inverse-cycle dual conjugator. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceLinearTorusPointsR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6
open FiniteFieldFixedMatricesR3 FiniteMatrixPrimaryOrbitsR3 FiniteTorusDualLabelsR3
open GeometricSourceLinearTorusPairR7 GeometricSourceProfileCycleCoordinatesR7
open GeometricSourceTorusTermsR6 GeometricSourceScalarFactorsR7
open ActualSourceScalarLabelsR5

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 0 < n) (mu : LinearLabels F L n)

def dualTuple : Fin n → Lˣ := GeometricSourceProfileCycleCoordinatesR7.dualTuple
  (scalarFrobenius F L) (commonLevel n) n mu
    (factorScalar F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (FiniteDualOrbitPowersR3.linear_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu)

theorem dualTuple_fixed :
    diagonalFrobenius F L n (torusPair F L n hn mu).permutation.symm false
      (dualTuple F L p ψ n mu) = dualTuple F L p ψ n mu := by
  funext i
  change scalarFrobenius F L (dualTuple F L p ψ n mu
    (permutation (scalarFrobenius F L) (commonLevel n) n mu i)) = dualTuple F L p ψ n mu i
  exact GeometricSourceProfileCycleCoordinatesR7.dualTuple_fixed
    (scalarFrobenius F L) (commonLevel n) n mu _ i

def dualMatrix : GeneralLinearGroup (Fin n) L :=
  GeometricSourceLinearTorusPairR7.dualConjugator F L n mu * diagonalUnit L (Fin n) (dualTuple F L p ψ n mu) *
    (GeometricSourceLinearTorusPairR7.dualConjugator F L n mu)⁻¹

theorem dualMatrix_fixed :
    matrixFrobenius F L n (datum F L n hn).permutation.symm (datum F L n hn).graph
      (dualMatrix F L p ψ n mu) = dualMatrix F L p ψ n mu := by
  exact ((torusPair F L n hn mu).dual_equation (dualTuple F L p ψ n mu)).trans
    (congrArg (fun u => (torusPair F L n hn mu).dualConjugator *
      diagonalUnit L (Fin (datum F L n hn).n) u * (torusPair F L n hn mu).dualConjugator⁻¹)
      (dualTuple_fixed F L p ψ n hn mu))

def dualPoint : dualTorusPoints F L (datum F L n hn) false (torusPair F L n hn mu) := by
  refine ⟨⟨ProjGenLinGroup.mk (dualMatrix F L p ψ n mu), ?_⟩, ?_⟩
  · exact ((datum F L n hn).projective_square (dualMatrix F L p ψ n mu)).trans
      (congrArg ProjGenLinGroup.mk (dualMatrix_fixed F L p ψ n hn mu))
  · exact ⟨dualMatrix F L p ψ n mu,
      ⟨diagonalUnit L (Fin n) (dualTuple F L p ψ n mu),
        ClassicalBlockDiagonalTorusR7.diagonal_mem_torus L n _, rfl⟩, rfl⟩

theorem dualPoint_value : (dualPoint F L p ψ n hn mu).val.val =
    ProjGenLinGroup.mk (dualMatrix F L p ψ n mu) := rfl

def primalPoint (x : Torus (scalarFrobenius F L) (commonLevel n) n mu)
    (hx : GeneralLinearGroup.det (GeometricSourceLinearTorusR6.embedding F L n mu x) = 1) :
    torusPoints F L (datum F L n hn) false (torusPair F L n hn mu) := by
  refine ⟨⟨unitEmbedding (algebraMap F L) (GeometricSourceLinearTorusR6.embedding F L n mu x), ?_⟩,
    original_embedding_mem_torus F L n hn mu x⟩
  constructor
  · change GeneralLinearGroup.det (unitEmbedding (algebraMap F L)
      (GeometricSourceLinearTorusR6.embedding F L n mu x)) = 1
    apply Units.ext
    change ((GeometricSourceLinearTorusR6.embedding F L n mu x).val.map (algebraMap F L)).det = 1
    have hd : (GeometricSourceLinearTorusR6.embedding F L n mu x).val.det = 1 := congrArg Units.val hx
    calc
      _ = algebraMap F L (GeometricSourceLinearTorusR6.embedding F L n mu x).val.det :=
        ((algebraMap F L).map_det _).symm
      _ = 1 := by rw [hd, map_one]
  · exact (generalLinearFixedEquiv F L (GeometricSourceLinearTorusR6.embedding F L n mu x)).property

theorem primalPoint_value (x : Torus (scalarFrobenius F L) (commonLevel n) n mu)
    (hx : GeneralLinearGroup.det (GeometricSourceLinearTorusR6.embedding F L n mu x) = 1) :
    (primalPoint F L n hn mu x hx).val.val =
      unitEmbedding (algebraMap F L) (GeometricSourceLinearTorusR6.embedding F L n mu x) := rfl

include hn in
theorem primalTuple_det_one (x : Torus (scalarFrobenius F L) (commonLevel n) n mu)
    (hx : GeneralLinearGroup.det (GeometricSourceLinearTorusR6.embedding F L n mu x) = 1) :
    (∏ i, primalTuple (scalarFrobenius F L) (commonLevel n) n mu x i) = 1 := by
  obtain ⟨u, hu, hprod, _⟩ := ClassicalTorusCoordinatesR8.exists_primal_coordinates F L
    (datum F L n hn) false (torusPair F L n hn mu) (primalPoint F L n hn mu x hx)
  rw [primalPoint_value, GeometricSourceLinearDiagonalizationR7.embedding_diagonal] at hu
  have he : diagonalUnit L (Fin n)
      (primalTuple (scalarFrobenius F L) (commonLevel n) n mu x) = diagonalUnit L (Fin n) u :=
    mul_left_cancel (mul_right_cancel hu)
  have hf : primalTuple (scalarFrobenius F L) (commonLevel n) n mu x = u := by
    funext i
    apply Units.ext
    simpa only [diagonalUnit, Matrix.diagonal_apply_eq] using
      congrArg (fun A : GeneralLinearGroup (Fin n) L => A.val i i) he
  rw [hf]
  exact hprod

end Feit.GeometricSourceLinearTorusPointsR8
