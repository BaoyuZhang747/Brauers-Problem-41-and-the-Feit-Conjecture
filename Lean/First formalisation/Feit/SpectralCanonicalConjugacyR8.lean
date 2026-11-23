import Feit.SourceParameterReindexR7
import Feit.SpectralCentralizerFrobeniusLangR8

/-! Exact changes between two multiplicity-index coordinates and the SAME
chosen standard Lang solution. A corrected intertwiner gives an actual
standard-Frobenius-fixed conjugator; the original matrix is retained. -/
noncomputable section
open scoped Classical
namespace Feit.SpectralCanonicalConjugacyR8
open Matrix MatrixPermutationConjugationR3 SourceParameterReindexR7
open StandardUnitaryMatrixActionsR7 WeightCentralizerFrobeniusPowerR6
open FiniteFieldFixedMatricesR3 WeightCentralizerFixedDeterminantR7
open ProjectiveDiagonalCentralizerR6 FiniteFrobeniusFixedFieldR6 FiniteClassicalLangStatementR6

theorem reindex_change (I J L : Type*) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Field L] (a a₀ : I≃J) (s : GeneralLinearGroup I L) :
    matrixEquiv I J L a s=permutationUnit L (a₀.symm.trans a)*matrixEquiv I J L a₀ s*
      (permutationUnit L (a₀.symm.trans a))⁻¹ := by
  rw [←reindex_units_eq_conjugation]
  apply Units.ext
  ext i j
  change s.val (a.symm i) (a.symm j)=
    s.val (a₀.symm (a₀ (a.symm i))) (a₀.symm (a₀ (a.symm j)))
  simp only [Equiv.symm_apply_apply]

theorem fixed_correction {G : Type*} [Group G] (A : MulAut G) (P H k s : G)
    (hH : A H=H*P) (hk : A k=k*P) :
    A (k*H⁻¹)=k*H⁻¹ ∧
      (k*H⁻¹)*(H*s*H⁻¹)*(k*H⁻¹)⁻¹=k*s*k⁻¹ := by
  constructor
  · rw [map_mul,map_inv,hH,hk]
    group
  · group

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I]

theorem exists_fixed_conjugator (b:Bool) (lam:I→Lˣ) (p:Equiv.Perm I)
    (hp : ∀i,lam (p i)=scalarAction L b (qFrobeniusEquiv F L) (lam i))
    (hLinear : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hUnitary : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (H k : GeneralLinearGroup I L)
    (hH : matrixAction L (qFrobeniusEquiv F L) b H=H*permutationUnit L p)
    (hk : matrixAction L (qFrobeniusEquiv F L) b (k*diagonalUnit L I lam*k⁻¹)=
      k*diagonalUnit L I lam*k⁻¹) :
    ∃u : GeneralLinearGroup I L,matrixAction L (qFrobeniusEquiv F L) b u=u ∧
      u*(H*diagonalUnit L I lam*H⁻¹)*u⁻¹=k*diagonalUnit L I lam*k⁻¹ := by
  have he : ambient I L (1:Equiv.Perm I) b (qFrobeniusEquiv F L)
      (k*diagonalUnit L I lam*k⁻¹)=k*diagonalUnit L I lam*k⁻¹ := by
    simpa only [SourceOptionalWordMatrixR8.ambient_eq,
      show permutationUnit L (1:Equiv.Perm I)=(1:GeneralLinearGroup I L) from map_one _,
      inv_one,one_mul,mul_one] using hk
  have ht : ∃k':GeneralLinearGroup I L,
      k'*diagonalUnit L I lam*k'⁻¹=k*diagonalUnit L I lam*k⁻¹ ∧
      permutationUnit L (1:Equiv.Perm I)*matrixAction L (qFrobeniusEquiv F L) b k'=
        k'*permutationUnit L p := by
    cases b
    · exact SpectralCentralizerFrobeniusLangR8.linear_transporter F L I lam p hp hLinear 1 k he
    · exact SpectralCentralizerFrobeniusLangR8.graph_transporter F L I lam p hp hLinear hUnitary 1 k he
  obtain ⟨k',hkt,hkp⟩ := ht
  have hpone : permutationUnit L (1:Equiv.Perm I)=(1:GeneralLinearGroup I L) := map_one _
  rw [hpone,one_mul] at hkp
  have hu := fixed_correction (matrixAction L (qFrobeniusEquiv F L) b)
    (permutationUnit L p) H k' (diagonalUnit L I lam) hH hkp
  exact ⟨k'*H⁻¹,hu.1,hu.2.trans hkt⟩

end Feit.SpectralCanonicalConjugacyR8
