import Feit.SpectralCanonicalConjugacyR8
import Feit.SourceStandardFrobeniusIndexR7

/-! Actual rational conjugacy to the SAME chosen original GL source point.
The input algebraic transporter is corrected inside its genuine eigenvalue
centralizer and then descended entrywise to GL(F). No finite conjugator or
semisimple-classification comparison is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSpectralConjugacyR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
open SourceLinearFixedReindexR6 SourceLinearLangChoiceR6 SourceLinearFrobeniusCentralizerR6
open ProjectiveDiagonalCentralizerR6 MatrixPermutationConjugationR3
open StandardUnitaryMatrixActionsR7 WeightCentralizerFixedDeterminantR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : LinearStatement F L)

theorem standard_matching (i:Fin n) :
    (eigenvalue L (scalarFrobenius F L) d n lam ∘ (indexEquiv F L d n lam).symm)
      (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam i)=
    scalarAction L false (qFrobeniusEquiv F L)
      ((eigenvalue L (scalarFrobenius F L) d n lam ∘ (indexEquiv F L d n lam).symm) i) := by
  change eigenvalue L (scalarFrobenius F L) d n lam
    ((indexEquiv F L d n lam).symm ((indexEquiv F L d n lam)
      (frobeniusIndex F L d n lam ((indexEquiv F L d n lam).symm i))))=_
  rw [Equiv.symm_apply_apply]
  exact one_mul _

include hn hLang in
theorem exists_finite_conjugator
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (k : GeneralLinearGroup (Fin n) L)
    (hk : MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L)
        (k*reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam)*k⁻¹)=
      k*reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam)*k⁻¹) :
    ∃u : GeneralLinearGroup (Fin n) F,
      unitEmbedding (algebraMap F L)
        (u*sourcePoint F L d n lam hn hLang*u⁻¹)=
      k*reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam)*k⁻¹ := by
  let v := eigenvalue L (scalarFrobenius F L) d n lam ∘ (indexEquiv F L d n lam).symm
  have hv : reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam)=
      diagonalUnit L (Fin n) v :=
    SourceParameterReindexR7.diagonal _ (Fin n) L (indexEquiv F L d n lam) _
  have hpone : permutationUnit L (1:Equiv.Perm (Fin n))=(1:GeneralLinearGroup (Fin n) L) := map_one _
  have hk' : WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L 1 false (qFrobeniusEquiv F L)
      (k*diagonalUnit L (Fin n) v*k⁻¹)=k*diagonalUnit L (Fin n) v*k⁻¹ := by
    rw [SourceOptionalWordMatrixR8.ambient_eq,hpone,inv_one,one_mul,mul_one,←hv]
    exact hk
  obtain ⟨k',hkt,hkp⟩ := SpectralCentralizerFrobeniusLangR8.linear_transporter F L (Fin n) v
    (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
    (standard_matching F L d n lam) hCycles 1 k hk'
  rw [hpone,one_mul] at hkp
  have hu := SpectralCanonicalConjugacyR8.fixed_correction
    (matrixAction L (qFrobeniusEquiv F L) false)
    (permutationUnit L (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam))
    (conjugator F L d n lam hn hLang) k' (diagonalUnit L (Fin n) v)
    (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang) hkp
  let uf : StandardLinearFixedPointsR6.fixedGL F L n :=
    ⟨k'*(conjugator F L d n lam hn hLang)⁻¹,hu.1⟩
  let u := (StandardLinearFixedPointsR6.equiv F L n).symm uf
  refine ⟨u,?_⟩
  rw [map_mul,map_mul,map_inv,SourceLinearLangChoiceR6.sourcePoint_embedding]
  rw [StandardLinearFixedPointsR6.equiv_symm_embedding]
  change uf.val*((conjugator F L d n lam hn hLang)*
    reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam)*
    (conjugator F L d n lam hn hLang)⁻¹)*uf.val⁻¹=_
  rw [hv]
  exact hu.2.trans hkt

end Feit.SourceLinearSpectralConjugacyR8
