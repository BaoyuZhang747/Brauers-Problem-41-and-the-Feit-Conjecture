import Feit.RationalSemisimpleScalarLabelsR8
import Feit.SourceLinearSpectralConjugacyR8
import Feit.SourceUnitarySpectralConjugacyR8

/-! Every rational semisimple projective parameter in the actual standard
linear or unitary coordinates is rationally conjugate to an original
scalar-label source point. Labels, finite torus level, algebraic transporter,
centralizer correction and finite conjugator are all constructed. The only
published premises are the exact universal matrix Lang instances. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalSemisimpleSourceConjugacyR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
open ProjectiveDiagonalCentralizerR6 MatrixPermutationConjugationR3
open RationalSemisimpleScalarLabelsR8 SourceParameterReindexR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (n:ℕ) (hn:0<n)

theorem linear_scalar_action : WeightCentralizerFixedDeterminantR7.scalarAction L false
    (qFrobeniusEquiv F L)=scalarFrobenius F L := rfl

theorem unitary_scalar_action : WeightCentralizerFixedDeterminantR7.scalarAction L true
    (qFrobeniusEquiv F L)=inverseFrobenius F L := rfl

theorem linear_source (hLang : LinearStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (s:ProjGenLinGroup (Fin n) L)
    (hs:ProjectiveMatrixFrobeniusR7.action (Fin n) L 1 false (qFrobeniusEquiv F L) s=s)
    (hsemisimple:∃k:GeneralLinearGroup (Fin n) L,∃mu:Fin n→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L (Fin n) mu*k⁻¹)) :
    ∃d:ℕ,∃hd:0<d,
      letI : Finite (fixedTorus (scalarFrobenius F L) d) :=
        (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L d hd).to_subtype
      letI : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
      ∃lam:ScalarLabels L (scalarFrobenius F L) d n,
      ∃u:GeneralLinearGroup (Fin n) F,
        ProjGenLinGroup.mk (unitEmbedding (algebraMap F L)
          (u*SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang*u⁻¹))=s := by
  have hex := exists_source_matrix F L (Fin n) 1 false s hs hsemisimple
  simp only [linear_scalar_action F L] at hex
  obtain ⟨d,hd,hex⟩ := hex
  refine ⟨d,hd,?_⟩
  letI : Finite (fixedTorus (scalarFrobenius F L) d) :=
        (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic F L d hd).to_subtype
  letI : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
  rw [Fintype.card_fin] at hex
  obtain ⟨lam,a,k,hfix,hproj⟩ := hex
  let a₀ := SourceLinearFixedReindexR6.indexEquiv F L d n lam
  let R := permutationUnit L (a₀.symm.trans a)
  let k₀ := k*R
  have hchange : matrixEquiv _ (Fin n) L a
      (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam)=
      R*SourceLinearFixedReindexR6.reindexGL F L d n lam
        (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam)*R⁻¹ :=
    SpectralCanonicalConjugacyR8.reindex_change _ (Fin n) L a a₀ _
  have htarget : k₀*SourceLinearFixedReindexR6.reindexGL F L d n lam
        (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam)*k₀⁻¹=
      k*matrixEquiv _ (Fin n) L a
        (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam)*k⁻¹ := by
    rw [hchange]
    dsimp only [k₀]
    group
  have hpone : permutationUnit L (1:Equiv.Perm (Fin n))=(1:GeneralLinearGroup (Fin n) L) := map_one _
  rw [SourceOptionalWordMatrixR8.ambient_eq,hpone,inv_one,one_mul,mul_one] at hfix
  change StandardUnitaryMatrixActionsR7.matrixAction L (qFrobeniusEquiv F L) false
    (k*matrixEquiv _ (Fin n) L a
      (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam)*k⁻¹)=_ at hfix
  rw [←htarget] at hfix
  obtain ⟨u,hu⟩ := SourceLinearSpectralConjugacyR8.exists_finite_conjugator
    F L d n lam hn hLang hCycles k₀ (hfix.trans htarget.symm)
  refine ⟨lam,u,?_⟩
  exact (congrArg ProjGenLinGroup.mk (hu.trans htarget)).trans hproj

variable (K:Type*) [Field K] [Algebra F K] (hquad:Module.finrank F K=2) (e:K→ₐ[F]L)

theorem unitary_source (hLang : UnitaryStatement F L)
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
    (s:ProjGenLinGroup (Fin n) L)
    (hs:ProjectiveMatrixFrobeniusR7.action (Fin n) L 1 true (qFrobeniusEquiv F L) s=s)
    (hsemisimple:∃k:GeneralLinearGroup (Fin n) L,∃mu:Fin n→Lˣ,
      s=ProjGenLinGroup.mk (k*diagonalUnit L (Fin n) mu*k⁻¹)) :
    ∃d:ℕ,∃hd:0<d,
      letI : Finite (fixedTorus (inverseFrobenius F L) d) :=
        (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L d hd).to_subtype
      letI : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
      ∃lam:ScalarLabels L (inverseFrobenius F L) d n,
      ∃u:CenteredStandardUnitaryGroupR3.standardGU F K hquad n,
        ProjGenLinGroup.mk (unitEmbedding e.toRingHom
          (u*SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e*u⁻¹).val)=s := by
  have hex := exists_source_matrix F L (Fin n) 1 true s hs hsemisimple
  simp only [unitary_scalar_action F L] at hex
  obtain ⟨d,hd,hex⟩ := hex
  refine ⟨d,hd,?_⟩
  letI : Finite (fixedTorus (inverseFrobenius F L) d) :=
        (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L d hd).to_subtype
  letI : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
  rw [Fintype.card_fin] at hex
  obtain ⟨lam,a,k,hfix,hproj⟩ := hex
  let a₀ := SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
  let R := permutationUnit L (a₀.symm.trans a)
  let k₀ := k*R
  have hchange : matrixEquiv _ (Fin n) L a
      (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)=
      R*SourceUnitaryFixedReindexR6.reindexGL F L d n lam
        (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)*R⁻¹ :=
    SpectralCanonicalConjugacyR8.reindex_change _ (Fin n) L a a₀ _
  have htarget : k₀*SourceUnitaryFixedReindexR6.reindexGL F L d n lam
        (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)*k₀⁻¹=
      k*matrixEquiv _ (Fin n) L a
        (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)*k⁻¹ := by
    rw [hchange]
    dsimp only [k₀]
    group
  have hpone : permutationUnit L (1:Equiv.Perm (Fin n))=(1:GeneralLinearGroup (Fin n) L) := map_one _
  rw [SourceOptionalWordMatrixR8.ambient_eq,hpone,inv_one,one_mul,mul_one] at hfix
  change StandardUnitaryMatrixActionsR7.matrixAction L (qFrobeniusEquiv F L) true
    (k*matrixEquiv _ (Fin n) L a
      (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)*k⁻¹)=_ at hfix
  rw [←htarget] at hfix
  obtain ⟨u,hu⟩ := SourceUnitarySpectralConjugacyR8.exists_finite_conjugator
    F L d n lam hn hLang K hquad e hCycles hOddCycles k₀ (hfix.trans htarget.symm)
  refine ⟨lam,u,?_⟩
  exact (congrArg ProjGenLinGroup.mk (hu.trans htarget)).trans hproj

end Feit.RationalSemisimpleSourceConjugacyR8
