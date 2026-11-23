import Feit.ConductorWidthParityNorm

/-! Determinant of an actual involution from its plus-space quotient.
The quotient action is proved to be minus the identity. -/

noncomputable section
namespace Feit.ConductorWidthWeil
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem determinant_involution (J : Module.End ℂ V) (hJ : J * J = 1) :
    LinearMap.det J =
      (-1 : ℂ) ^ Module.finrank ℂ (V ⧸ LinearMap.range (plusProjection J)) := by
  let S := LinearMap.range (plusProjection J)
  have hS : S ≤ S.comap J := by
    intro v hv
    change J v ∈ S
    rw [(mem_plusProjection_range J hJ v).mp hv]
    exact hv
  have hres : J.restrict hS = (1 : Module.End ℂ S) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (mem_plusProjection_range J hJ v.val).mp v.property
  have hQ : S.mapQ S J hS = (-1 : ℂ) • (1 : Module.End ℂ (V ⧸ S)) := by
    apply LinearMap.ext
    intro v
    refine Submodule.Quotient.induction_on S v (fun x => ?_)
    change (Submodule.Quotient.mk (J x) : V ⧸ S) =
      Submodule.Quotient.mk ((-1 : ℂ) • x)
    apply (Submodule.Quotient.eq S).mpr
    refine ⟨(2 : ℂ) • x, ?_⟩
    change plusProjection J ((2 : ℂ) • x) = J x - (-1 : ℂ) • x
    simp only [plusProjection, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, map_smul]
    module
  rw [LinearMap.det_eq_det_mul_det S J hS, hres, hQ, map_one, one_mul,
    LinearMap.det_smul, map_one, mul_one]

end Feit.ConductorWidthWeil
