import Feit.RationalSemisimpleSpectralDataR8
import Feit.FiniteScalarFrobeniusOrbitsR3

/-! Every actual rational semisimple projective matrix has original scalar
orbit labels at a derived positive finite torus level. The source matrix is
retained through an explicit index equivalence and an algebraic conjugator;
its resulting GL lift is genuinely fixed. Rationality of the transporter
itself is a separate centralizer-Lang step. -/
noncomputable section
open scoped Classical
namespace Feit.RationalSemisimpleScalarLabelsR8
open Matrix WeightCentralizerFrobeniusPowerR6 WeightCentralizerFixedDeterminantR7
open FiniteTorusCharacterFourierR3 FiniteFieldFixedMatricesR3 ProjectiveMatrixFrobeniusR7
open SourceScalarDualOrbitsR5 ProjectiveDiagonalCentralizerR6
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def scalarTorusFinite (b : Bool) (d : ℕ) (hd : 0<d) :
    Finite (fixedTorus (scalarAction L b (qFrobeniusEquiv F L)) d) := by
  cases b
  · exact (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L d hd).to_subtype
  · exact (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L d hd).to_subtype

variable [IsAlgClosed L] (I : Type*) [Fintype I] [DecidableEq I]

theorem exists_source_matrix (e : Equiv.Perm I) (b : Bool) (s : ProjGenLinGroup I L)
    (hs : action I L e b (qFrobeniusEquiv F L) s=s)
    (hsemisimple : ∃k : GeneralLinearGroup I L,∃mu : I→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L I mu*k⁻¹)) :
    ∃d : ℕ,∃hd : 0<d,
      letI := scalarTorusFinite F L b d hd
      letI : Fintype (fixedTorus (scalarAction L b (qFrobeniusEquiv F L)) d) := Fintype.ofFinite _
      ∃lam : ScalarLabels L (scalarAction L b (qFrobeniusEquiv F L)) d (Fintype.card I),
      ∃a : ScalarLabelProjectiveCentralizerR6.Index L (scalarAction L b (qFrobeniusEquiv F L))
        d (Fintype.card I) lam ≃ I,∃k : GeneralLinearGroup I L,
      let source := Units.mapEquiv (Matrix.reindexRingEquiv L a).toMulEquiv
        (ScalarLabelProjectiveCentralizerR6.matrix L (scalarAction L b (qFrobeniusEquiv F L))
          d (Fintype.card I) lam)
      ambient I L e b (qFrobeniusEquiv F L) (k*source*k⁻¹)=k*source*k⁻¹ ∧
      ProjGenLinGroup.mk (k*source*k⁻¹)=s := by
  obtain ⟨k,mu,hfix,hproj,hmu⟩ :=
    RationalSemisimpleSpectralDataR8.exists_fixed_diagonal_lift L I F e b s hs hsemisimple
  let phi := scalarAction L b (qFrobeniusEquiv F L)
  let d := SpectralMultiplicityCommonLevelR8.commonLevel L I phi mu hmu
  have hd : 0<d := SpectralMultiplicityCommonLevelR8.commonLevel_pos L I phi mu hmu
  have hlevel : ∀i,mu i∈fixedTorus phi d :=
    SpectralMultiplicityCommonLevelR8.eigenvalue_mem L I phi mu hmu
  refine ⟨d,hd,?_⟩
  letI := scalarTorusFinite F L b d hd
  letI : Fintype (fixedTorus (scalarAction L b (qFrobeniusEquiv F L)) d) := Fintype.ofFinite _
  let lam := SpectralMultiplicityScalarLabelsR8.labels L I phi mu d hmu hlevel
  let a := SpectralMultiplicityScalarLabelsR8.indexEquiv L I phi mu d hmu hlevel
  refine ⟨lam,a,k,?_,?_⟩
  · rw [SpectralMultiplicityScalarLabelsR8.matrix_reindex]
    exact hfix
  · rw [SpectralMultiplicityScalarLabelsR8.matrix_reindex]
    exact hproj

end Feit.RationalSemisimpleScalarLabelsR8
