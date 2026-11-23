import Feit.GeometricSourceUnitaryTorusPairR8
import Feit.GeometricSourceProfileRootCoordinatesR8
import Feit.ClassicalTorusCoordinatesR8
import Feit.StandardUnitaryFixedPointsR6

/-! Actual primal and dual points for the original unitary profile torus.
Both points retain the original embedding and SAME-psi scalar factors.
Their rationality and torus-coordinate equations are derived. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceUnitaryTorusPointsR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6
open MatrixGraphFrobeniusR3
open FiniteFieldFixedMatricesR3 FiniteUnitaryEigenKernelProfilesR3 FiniteTorusDualLabelsR3
open GeometricSourceUnitaryTorusPairR8 GeometricSourceProfileCycleCoordinatesR7
open GeometricSourceTorusTermsR6 GeometricSourceScalarFactorsR7 ActualSourceScalarLabelsR5

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 0<n) (mu : UnitaryLabels F L n)

def dualTuple : Fin n → Lˣ := GeometricSourceProfileCycleCoordinatesR7.dualTuple
  (inverseFrobenius F L) (commonLevel n) n mu
    (factorScalar F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu)

theorem dualTuple_fixed :
    diagonalFrobenius F L n (permutation (inverseFrobenius F L) (commonLevel n) n mu).symm true
      (dualTuple F L p ψ n mu) = dualTuple F L p ψ n mu := by
  funext i
  change inverseFrobenius F L (dualTuple F L p ψ n mu
    (permutation (inverseFrobenius F L) (commonLevel n) n mu i)) = dualTuple F L p ψ n mu i
  exact GeometricSourceProfileCycleCoordinatesR7.dualTuple_fixed
    (inverseFrobenius F L) (commonLevel n) n mu _ i

def dualMatrix : GeneralLinearGroup (Fin n) L :=
  GeometricSourceUnitaryTorusPairR8.dualConjugator F L K hquad e hGrove n mu *
    diagonalUnit L (Fin n) (dualTuple F L p ψ n mu) *
      (GeometricSourceUnitaryTorusPairR8.dualConjugator F L K hquad e hGrove n mu)⁻¹

theorem dualMatrix_fixed :
    matrixFrobenius F L n (datum F L n hn).permutation.symm (datum F L n hn).graph
      (dualMatrix F K L hquad e hGrove p ψ n mu) = dualMatrix F K L hquad e hGrove p ψ n mu := by
  exact ((torusPair F L K hquad e hGrove n hn mu).dual_equation (dualTuple F L p ψ n mu)).trans
    (congrArg (fun u => (torusPair F L K hquad e hGrove n hn mu).dualConjugator *
      diagonalUnit L (Fin (datum F L n hn).n) u *
        (torusPair F L K hquad e hGrove n hn mu).dualConjugator⁻¹) (dualTuple_fixed F L p ψ n mu))

def dualPoint : dualTorusPoints F L (datum F L n hn) false (torusPair F L K hquad e hGrove n hn mu) := by
  refine ⟨⟨ProjGenLinGroup.mk (dualMatrix F K L hquad e hGrove p ψ n mu), ?_⟩, ?_⟩
  · exact ((datum F L n hn).projective_square (dualMatrix F K L hquad e hGrove p ψ n mu)).trans
      (congrArg ProjGenLinGroup.mk (dualMatrix_fixed F K L hquad e hGrove p ψ n hn mu))
  · exact ⟨dualMatrix F K L hquad e hGrove p ψ n mu,
      ⟨diagonalUnit L (Fin n) (dualTuple F L p ψ n mu),
        ClassicalBlockDiagonalTorusR7.diagonal_mem_torus L n _, rfl⟩, rfl⟩

theorem dualPoint_value : (dualPoint F K L hquad e hGrove p ψ n hn mu).val.val =
    ProjGenLinGroup.mk (dualMatrix F K L hquad e hGrove p ψ n mu) := rfl

def primalPoint (x : Torus (inverseFrobenius F L) (commonLevel n) n mu)
    (hx : GeneralLinearGroup.det (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val = 1) :
    torusPoints F L (datum F L n hn) false (torusPair F L K hquad e hGrove n hn mu) := by
  refine ⟨⟨unitEmbedding e.toRingHom (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val, ?_⟩,
    original_embedding_mem_torus F L K hquad e hGrove n hn mu x⟩
  constructor
  · change GeneralLinearGroup.det (unitEmbedding e.toRingHom
      (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val) = 1
    apply Units.ext
    change ((GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val.val.map e).det = 1
    have hd : (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val.val.det = 1 :=
      congrArg Units.val hx
    calc
      _ = e (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val.val.det :=
        (e.toRingHom.map_det _).symm
      _ = 1 := by rw [hd, map_one]
  · change inverseTranspose (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L)
      (unitEmbedding e.toRingHom (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val)) = _
    exact (StandardUnitaryFixedPointsR6.standardF_apply F L n _).symm.trans
      (StandardUnitaryFixedPointsR6.equiv F L n K hquad e
        (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x)).property

theorem primalPoint_value (x : Torus (inverseFrobenius F L) (commonLevel n) n mu)
    (hx : GeneralLinearGroup.det (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val = 1) :
    (primalPoint F K L hquad e hGrove n hn mu x hx).val.val =
      unitEmbedding e.toRingHom (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val := rfl

include hn in
theorem primalTuple_det_one (x : Torus (inverseFrobenius F L) (commonLevel n) n mu)
    (hx : GeneralLinearGroup.det (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val = 1) :
    (∏ i, primalTuple (inverseFrobenius F L) (commonLevel n) n mu x i) = 1 := by
  obtain ⟨u, hu, hprod, _⟩ := ClassicalTorusCoordinatesR8.exists_primal_coordinates F L
    (datum F L n hn) false (torusPair F L K hquad e hGrove n hn mu)
      (primalPoint F K L hquad e hGrove n hn mu x hx)
  rw [primalPoint_value, GeometricSourceUnitaryDiagonalizationR8.embedding_diagonal] at hu
  have he : diagonalUnit L (Fin n)
      (primalTuple (inverseFrobenius F L) (commonLevel n) n mu x) = diagonalUnit L (Fin n) u :=
    mul_left_cancel (mul_right_cancel hu)
  have hf : primalTuple (inverseFrobenius F L) (commonLevel n) n mu x = u := by
    funext i
    apply Units.ext
    simpa only [diagonalUnit, Matrix.diagonal_apply_eq] using
      congrArg (fun A : GeneralLinearGroup (Fin n) L => A.val i i) he
  rw [hf]
  exact hprod

end Feit.GeometricSourceUnitaryTorusPointsR8
