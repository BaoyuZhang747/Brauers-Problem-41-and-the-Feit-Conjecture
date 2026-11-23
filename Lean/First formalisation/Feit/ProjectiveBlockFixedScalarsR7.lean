import Feit.ProjectiveBlockFixedQuotientR7
import Feit.FullProjectiveCentralizerR6

/-! The kernel of the actual fixed-block projection is the COMMON rational
scalar subgroup. It is not a separate scalar subgroup for each block.
Both coefficient and inverse-coefficient Frobenius are retained. -/

noncomputable section
open scoped Classical
namespace Feit.ProjectiveBlockFixedScalarsR7
open Matrix LangFixedTransporterR3 GeneralLinearWeightCentralizerR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerFixedDeterminantR7
open FiniteFieldFixedMatricesR3 ProjectiveMatrixFixedFiniteR7
open ProjectiveBlockFixedQuotientR7

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] (w : I → ℤ)
  (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]

abbrev fixedScalars (b : Bool) :=
  fixedSubgroup (scalarAction L b (qFrobeniusEquiv F L))

def scalarEmbedding (e : Equiv.Perm I) (b : Bool) :
    fixedScalars L F b →* fixedBlock I L w F e b where
  toFun a := ⟨GeneralLinearGroup.scalar I a.val,⟨scalar_mem I L w a.val,by
    change ambient I L e b (qFrobeniusEquiv F L) (GeneralLinearGroup.scalar I a.val)=
      GeneralLinearGroup.scalar I a.val
    rw [ambient_scalar]
    exact congrArg (GeneralLinearGroup.scalar I) a.property⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

theorem scalarEmbedding_apply (e : Equiv.Perm I) (b : Bool) (a : fixedScalars L F b) :
    (scalarEmbedding I L w F e b a).val=GeneralLinearGroup.scalar I a.val := rfl

theorem scalarEmbedding_mem_kernel (e : Equiv.Perm I) (b : Bool)
    (a : fixedScalars L F b) :
    scalarEmbedding I L w F e b a∈(fixedBlockProjection I L w F e b).ker := by
  apply Subtype.ext
  exact ProjGenLinGroup.mk_scalar a.val

variable [Nonempty I]

theorem scalarEmbedding_injective (e : Equiv.Perm I) (b : Bool) :
    Function.Injective (scalarEmbedding I L w F e b) := by
  intro a₁ a₂ hab
  apply Subtype.ext
  apply FullProjectiveCentralizerR6.scalar_injective L I
  exact congrArg (fun g : fixedBlock I L w F e b => g.val) hab

theorem projection_kernel_eq_range (e : Equiv.Perm I) (b : Bool) :
    (fixedBlockProjection I L w F e b).ker=(scalarEmbedding I L w F e b).range := by
  apply le_antisymm
  · intro g hg
    have hmk : ProjGenLinGroup.mk g.val=1 := congrArg Subtype.val hg
    have hmk' : ProjGenLinGroup.mk (1 : GeneralLinearGroup I L)=ProjGenLinGroup.mk g.val := by
      rw [map_one,hmk]
    obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hmk'
    have hag : GeneralLinearGroup.scalar I a=g.val := by simpa only [one_mul] using ha
    have hfix : scalarAction L b (qFrobeniusEquiv F L) a=a := by
      apply FullProjectiveCentralizerR6.scalar_injective L I
      rw [←ambient_scalar,hag]
      exact g.property.2
    exact ⟨⟨a,hfix⟩,Subtype.ext hag⟩
  · rintro g ⟨a,rfl⟩
    exact scalarEmbedding_mem_kernel I L w F e b a

instance scalarRange_normal (e : Equiv.Perm I) (b : Bool) :
    (scalarEmbedding I L w F e b).range.Normal := by
  rw [←projection_kernel_eq_range]
  infer_instance

variable [IsAlgClosed L]

def scalarQuotientEquiv (e : Equiv.Perm I) (b : Bool) :
    (fixedBlock I L w F e b ⧸ (scalarEmbedding I L w F e b).range) ≃*
      fixedProjectiveBlock I L w F e b :=
  (QuotientGroup.quotientMulEquivOfEq (projection_kernel_eq_range I L w F e b).symm).trans
    (fixedBlockQuotientEquiv I L w F e b)

end Feit.ProjectiveBlockFixedScalarsR7
