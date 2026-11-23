import Feit.SpectralCanonicalConjugacyR8
import Feit.SourceStandardFrobeniusIndexR7

/-! Actual rational conjugacy to the SAME chosen original GU source point.
The input algebraic transporter is corrected inside its genuine eigenvalue
centralizer and then descended entrywise to GU(F). No finite conjugator or
semisimple-classification comparison is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitarySpectralConjugacyR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
open SourceUnitaryFixedReindexR6 SourceUnitaryLangDescentR6 SourceUnitaryFrobeniusCentralizerR6
open StandardUnitaryFixedPointsR6 CenteredStandardUnitaryGroupR3
open ProjectiveDiagonalCentralizerR6 MatrixPermutationConjugationR3
open StandardUnitaryMatrixActionsR7 WeightCentralizerFixedDeterminantR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : UnitaryStatement F L)

theorem standard_matching (i:Fin n) :
    (eigenvalue L (inverseFrobenius F L) d n lam ∘ (indexEquiv F L d n lam).symm)
      (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam i)=
    scalarAction L true (qFrobeniusEquiv F L)
      ((eigenvalue L (inverseFrobenius F L) d n lam ∘ (indexEquiv F L d n lam).symm) i) := by
  change eigenvalue L (inverseFrobenius F L) d n lam
    ((indexEquiv F L d n lam).symm ((indexEquiv F L d n lam)
      (frobeniusIndex F L d n lam ((indexEquiv F L d n lam).symm i))))=_
  rw [Equiv.symm_apply_apply]
  exact one_mul _

variable (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

include hn hLang in
theorem exists_finite_conjugator
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hOddCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (k : GeneralLinearGroup (Fin n) L)
    (hk : matrixAction L (qFrobeniusEquiv F L) true
        (k*reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)*k⁻¹)=
      k*reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)*k⁻¹) :
    ∃u : standardGU F K hquad n,
      unitEmbedding e.toRingHom
        (u*sourcePoint F L d n lam hn hLang K hquad e*u⁻¹).val=
      k*reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)*k⁻¹ := by
  let v := eigenvalue L (inverseFrobenius F L) d n lam ∘ (indexEquiv F L d n lam).symm
  have hv : reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)=
      diagonalUnit L (Fin n) v :=
    SourceParameterReindexR7.diagonal _ (Fin n) L (indexEquiv F L d n lam) _
  have hpone : permutationUnit L (1:Equiv.Perm (Fin n))=(1:GeneralLinearGroup (Fin n) L) := map_one _
  have hk' : WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L 1 true (qFrobeniusEquiv F L)
      (k*diagonalUnit L (Fin n) v*k⁻¹)=k*diagonalUnit L (Fin n) v*k⁻¹ := by
    rw [SourceOptionalWordMatrixR8.ambient_eq,hpone,inv_one,one_mul,mul_one,←hv]
    exact hk
  obtain ⟨k',hkt,hkp⟩ := SpectralCentralizerFrobeniusLangR8.graph_transporter F L (Fin n) v
    (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)
    (standard_matching F L d n lam) hCycles hOddCycles 1 k hk'
  rw [hpone,one_mul] at hkp
  have hF : standardF F L n=matrixAction L (qFrobeniusEquiv F L) true := by
    ext g
    rw [standardF_apply]
    rfl
  have hu := SpectralCanonicalConjugacyR8.fixed_correction
    (matrixAction L (qFrobeniusEquiv F L) true)
    (permutationUnit L (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam))
    (solution F L d n lam hn hLang) k' (diagonalUnit L (Fin n) v)
    (by rw [←hF]
        exact SourceStandardFrobeniusIndexR7.Unitary.solution_standardF F L d n lam hn hLang) hkp
  let uf : StandardUnitaryFixedPointsR6.fixedGU F L n :=
    ⟨k'*(solution F L d n lam hn hLang)⁻¹,by
      change standardF F L n _=_
      rw [hF]
      exact hu.1⟩
  let u := (StandardUnitaryFixedPointsR6.equiv F L n K hquad e).symm uf
  refine ⟨u,?_⟩
  change unitEmbedding e.toRingHom
    (u.val*(sourcePoint F L d n lam hn hLang K hquad e).val*u.val⁻¹)=_
  rw [map_mul,map_mul,map_inv,SourceUnitaryLangDescentR6.sourcePoint_embedding]
  rw [StandardUnitaryFixedPointsR6.equiv_symm_embedding]
  change uf.val*((solution F L d n lam hn hLang)*
    reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)*
    (solution F L d n lam hn hLang)⁻¹)*uf.val⁻¹=_
  rw [hv]
  exact hu.2.trans hkt

end Feit.SourceUnitarySpectralConjugacyR8
