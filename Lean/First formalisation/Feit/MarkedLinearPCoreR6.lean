import Feit.NormalPCoreR6
import Feit.MatrixGeneralLinearPCoreR6
import Feit.MarkedSpecialLinearParabolicR6
import Feit.MarkedLinearLeviFactorsR6
import Feit.MarkedLinearRadicalPGroupR6

/-! Compute the defining-characteristic p-cores of the actual marked
linear Levi and parabolic, including the SL intersections. -/

noncomputable section
namespace Feit.MarkedLinearPCoreR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearRadicalNormalizerR6
open MarkedSpecialLinearParabolicR6 MarkedLinearLeviFactorsR6 MarkedLinearRadicalPGroupR6
open NormalPCoreR6

variable (K : Type*) [Field K] (l v : ℕ)

def specialLeviEquiv : specialLevi K l v ≃* leviSpecial K l v where
  toFun m := ⟨⟨Matrix.SpecialLinearGroup.toGL m.val, m.property⟩,
    GeneralLinearDeterminantQuotientR3.determinant_toGL K (Index l v) m.val⟩
  invFun t := ⟨⟨t.val.val.val, congrArg Units.val t.property⟩, t.val.property⟩
  left_inv m := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv t := by apply Subtype.ext; apply Subtype.ext; apply Units.ext; rfl
  map_mul' m n := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul Matrix.SpecialLinearGroup.toGL m.val n.val

variable [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem generalLinear_pCore (d : ℕ) : pCore p (Matrix.GeneralLinearGroup (Fin d) K) = ⊥ := by
  apply pCore_eq_bot_of_all_normal
  intro P hP hp
  letI := hP
  exact MatrixGeneralLinearPCoreR6.normal_p_subgroup_eq_bot K (Fin d) p P hp

theorem levi_pCore : pCore p (levi K l v) = ⊥ := by
  apply pCore_eq_bot_of_mulEquiv p (leviEquiv K l v)
  exact pCore_prod_eq_bot p (generalLinear_pCore K p l)
    (pCore_prod_eq_bot p (generalLinear_pCore K p v) (generalLinear_pCore K p l))

theorem leviSpecial_pCore : pCore p (leviSpecial K l v) = ⊥ :=
  pCore_normal_subgroup_eq_bot p (leviSpecial K l v) (levi_pCore K l v p)

theorem specialLevi_pCore : pCore p (specialLevi K l v) = ⊥ :=
  pCore_eq_bot_of_mulEquiv p (specialLeviEquiv K l v) (leviSpecial_pCore K l v p)

theorem radicalInParabolic_isPGroup : IsPGroup p (radicalInParabolic K l v) := by
  have h := radical_isPGroup K l v p
  exact h.of_equiv ((radicalInParabolic K l v).equivMapOfInjective
    (parabolic K l v).subtype Subtype.val_injective).symm

theorem parabolic_pCore : pCore p (parabolic K l v) = radicalInParabolic K l v :=
  pCore_eq_ker p (leviProjection K l v) (leviProjection_surjective K l v)
    (radicalInParabolic_isPGroup K l v p) (levi_pCore K l v p)

theorem parabolic_pCore_image :
    (pCore p (parabolic K l v)).map (parabolic K l v).subtype = unipotentRadical K l v := by
  rw [parabolic_pCore]
  rfl

theorem specialRadical_isPGroup : IsPGroup p (specialRadical K l v) :=
  (radical_isPGroup K l v p).comap_of_injective Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective

theorem specialParabolic_pCore : pCore p (specialParabolic K l v) =
    (specialRadical K l v).subgroupOf (specialParabolic K l v) := by
  rw [specialRadical_eq_kernel]
  apply pCore_eq_ker p (specialLeviProjection K l v) (specialLeviProjection_surjective K l v)
  · rw [← specialRadical_eq_kernel]
    exact (specialRadical_isPGroup K l v p).comap_subtype
  · exact specialLevi_pCore K l v p

theorem specialParabolic_pCore_image :
    (pCore p (specialParabolic K l v)).map (specialParabolic K l v).subtype =
      specialRadical K l v := by
  rw [specialParabolic_pCore]
  exact Subgroup.map_subgroupOf_eq_of_le (specialRadical_le_parabolic K l v)

end Feit.MarkedLinearPCoreR6
