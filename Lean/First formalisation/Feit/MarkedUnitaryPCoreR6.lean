import Feit.MarkedUnitaryRadicalPGroupR6
import Feit.MarkedUnitarySpecialProjectionR6
import Feit.StandardUnitaryPCoreR6
import Feit.MarkedLinearPCoreR6

/-! The p-core of the genuine paired unitary Levi is trivial; the actual
parabolic p-core is its diagonal-projection kernel, also in determinant one. -/

noncomputable section
namespace Feit.MarkedUnitaryPCoreR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryParabolicProjectionR6 MarkedUnitaryDeterminantR6
open MarkedUnitarySpecialProjectionR6 MarkedUnitaryRadicalPGroupR6 NormalPCoreR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

theorem radical_le_parabolicSpecial :
    radicalInParabolic F K hquad l v ≤ parabolicSpecial F K hquad l v := by
  intro g hg
  change parabolicDet F K hquad l v g = 1
  rw [← determinant_projection]
  change leviDet F K hquad l v (leviProjection F K hquad l v g) = 1
  change leviProjection F K hquad l v g = 1 at hg
  rw [hg, map_one]

theorem specialProjection_ker : (specialProjection F K hquad l v).ker =
    (radicalInParabolic F K hquad l v).comap (parabolicSpecial F K hquad l v).subtype := by
  ext g
  change specialProjection F K hquad l v g = 1 ↔ leviProjection F K hquad l v g.val = 1
  exact Subtype.ext_iff

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem levi_pCore : pCore p (unitaryLevi F K hquad l v) = ⊥ := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  apply pCore_eq_bot_of_mulEquiv p (leviEquiv F K hquad l v)
  exact pCore_prod_eq_bot p (MarkedLinearPCoreR6.generalLinear_pCore K p l)
    (StandardUnitaryPCoreR6.pCore_eq_bot F K hquad v p)

theorem leviSpecial_pCore : pCore p (leviSpecial F K hquad l v) = ⊥ :=
  pCore_normal_subgroup_eq_bot p (leviSpecial F K hquad l v) (levi_pCore F K hquad l v p)

theorem parabolic_pCore : pCore p (MarkedUnitaryFlagR6.parabolic F K hquad l v) =
    radicalInParabolic F K hquad l v :=
  pCore_eq_ker p (leviProjection F K hquad l v) (leviProjection_surjective F K hquad l v)
    (radicalInParabolic_isPGroup F K hquad l v p) (levi_pCore F K hquad l v p)

theorem parabolic_pCore_image :
    (pCore p (MarkedUnitaryFlagR6.parabolic F K hquad l v)).map
      (MarkedUnitaryFlagR6.parabolic F K hquad l v).subtype = unipotentRadical F K hquad l v := by
  rw [parabolic_pCore]
  rfl

theorem parabolicSpecial_pCore : pCore p (parabolicSpecial F K hquad l v) =
    (radicalInParabolic F K hquad l v).comap (parabolicSpecial F K hquad l v).subtype := by
  rw [← specialProjection_ker]
  apply pCore_eq_ker p (specialProjection F K hquad l v) (specialProjection_surjective F K hquad l v)
  · rw [specialProjection_ker]
    exact (radicalInParabolic_isPGroup F K hquad l v p).comap_subtype
  · exact leviSpecial_pCore F K hquad l v p

theorem parabolicSpecial_pCore_image :
    (pCore p (parabolicSpecial F K hquad l v)).map (parabolicSpecial F K hquad l v).subtype =
      radicalInParabolic F K hquad l v := by
  rw [parabolicSpecial_pCore]
  exact Subgroup.map_subgroupOf_eq_of_le (radical_le_parabolicSpecial F K hquad l v)

end Feit.MarkedUnitaryPCoreR6
