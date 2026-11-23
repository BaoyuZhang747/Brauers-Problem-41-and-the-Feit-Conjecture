import Feit.StandardUnitaryCenterEquivalenceR6
import Feit.DeterminantScalarTorusR5
import Feit.SourceFiniteFieldConventionR5

/-! Literal scalar embeddings for the whole classical centers and their
faithful images under the original whole-unit source convention. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalCenterEmbeddingR6
open FiniteCyclicPowerKernelR6 StandardUnitaryCenterEquivalenceR6
open CenteredStandardSpecialUnitaryR3 CenteredStandardUnitaryGroupR3
open CenteredUnitaryScalarCentralizerR3 DeterminantScalarTorusR5

def linearAmbientCenter (F : Type*) [Field F] (n : ℕ) (x : Fˣ) :
    Subgroup.center (Matrix (Fin n) (Fin n) F)ˣ :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin n) x,by
    apply Subgroup.mem_center_iff.mpr
    intro B
    apply Units.ext
    exact (Matrix.scalar_commute (n:=Fin n) (x:F) (Commute.all _) B.val).symm⟩

theorem linear_center_toGL (F : Type*) [Field F] (n : ℕ) (hn : 0<n)
    (z : Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) :
    Matrix.SpecialLinearGroup.toGL z.val=
      (linearAmbientCenter F n (linearCenterEquiv F n hn z).val).val := by
  apply Units.ext
  change (z.val:Matrix (Fin n) (Fin n) F)=
    Matrix.scalar (Fin n) ((linearCenterEquiv F n hn z).val:F)
  have hs := (Matrix.SpecialLinearGroup.scalar_eq_coe_self_center z (⟨0,hn⟩ : Fin n)).symm
  simpa only [linearCenterEquiv,MulEquiv.trans_apply,MulEquiv.subgroupCongr_apply,
    Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'_apply,
    rootsOfUnity.val_mkOfPowEq_coe] using hs

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p)

def linearPsi (n : ℕ) : rootsOfUnity n F →* ℂˣ where
  toFun x := (ψ (linearUnitsEquiv F L x.val).val).val
  map_one' := by simp
  map_mul' x y := by simp

theorem linearPsi_injective (n : ℕ) : Function.Injective (linearPsi F L p ψ n) := by
  intro x y he
  apply Subtype.ext
  apply (linearUnitsEquiv F L).injective
  apply Subtype.ext
  apply ψ.injective
  apply Subtype.ext
  exact he

variable (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2)
  (e : K →ₐ[F] L)

def unitaryAmbientCenter (n : ℕ) (x : normOneUnits F K hquad) :
    Subgroup.center (standardGU F K hquad n) :=
  ⟨ScalarPrimaryIndicesR6.standardScalar F K hquad n x,by
    apply Subgroup.mem_center_iff.mpr
    intro B
    apply Subtype.ext
    apply Units.ext
    exact (Matrix.scalar_commute (n:=Fin n) (x.val:K) (Commute.all _) B.val.val).symm⟩

theorem unitary_center_toGU (n : ℕ) (hn : 3≤n) (h2 : (2:K)≠0)
    (z : Subgroup.center (standardSU F K hquad n)) :
    toGU F K hquad n z.val=
      (unitaryAmbientCenter F K hquad n (centerEquiv F K hquad n hn h2 z).val).val := by
  rw [centerEquiv_scalar F K hquad n hn h2 z]
  rfl

def unitaryPsi (n : ℕ) : ScalarTorsion F K hquad n →* ℂˣ where
  toFun x := (ψ (unitaryUnitsEquiv F L K hquad e x.val).val).val
  map_one' := by simp
  map_mul' x y := by simp

theorem unitaryPsi_injective (n : ℕ) : Function.Injective (unitaryPsi F L p ψ K hquad e n) := by
  intro x y he
  apply Subtype.ext
  apply (unitaryUnitsEquiv F L K hquad e).injective
  apply Subtype.ext
  apply ψ.injective
  apply Subtype.ext
  exact he

end Feit.ClassicalCenterEmbeddingR6
