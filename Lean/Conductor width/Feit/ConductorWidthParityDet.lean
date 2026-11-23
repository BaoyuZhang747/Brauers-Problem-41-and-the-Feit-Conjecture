import Feit.ConductorWidthParityNorm

/-! The determinant on the parity-plus space is the determinant of an
explicit polynomial operator on the whole space. This permits direct
transport under coefficient field automorphisms. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open CyclicIrreducibleExtension InvariantCharacterIntertwiners

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def plusFill (J T : Module.End ℂ V) : Module.End ℂ V :=
  plusProjection J * T + (1 - plusProjection J)

theorem plusProjection_on_range (J : Module.End ℂ V) (hJ : J * J = 1)
    (v : V) (hv : v ∈ LinearMap.range (plusProjection J)) : plusProjection J v = v := by
  obtain ⟨w, rfl⟩ := hv
  exact LinearMap.congr_fun (plusProjection_idempotent J hJ) w

theorem plusFill_on_range (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V))
    (v : V) (hv : v ∈ LinearMap.range (plusProjection J)) :
    plusFill J u.val v = u.val v := by
  have hu := (plusProjection_invariant J hJ u hc v).mpr hv
  change plusProjection J (u.val v) + (v - plusProjection J v) = u.val v
  rw [plusProjection_on_range J hJ _ hu, plusProjection_on_range J hJ _ hv, sub_self, add_zero]

theorem determinant_plusFill (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    LinearMap.det (plusFill J u.val) = LinearMap.det (plusUnit J hJ u hc).val := by
  let S := LinearMap.range (plusProjection J)
  have hS : S ≤ S.comap (plusFill J u.val) := by
    intro v hv
    change plusFill J u.val v ∈ S
    rw [plusFill_on_range J hJ u hc v hv]
    exact (plusProjection_invariant J hJ u hc v).mpr hv
  have hres : (plusFill J u.val).restrict hS = (plusUnit J hJ u hc).val := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact plusFill_on_range J hJ u hc v.val v.property
  have hQ : S.mapQ S (plusFill J u.val) hS = (1 : Module.End ℂ (V ⧸ S)) := by
    apply LinearMap.ext
    intro v
    refine Submodule.Quotient.induction_on S v (fun x => ?_)
    change (Submodule.Quotient.mk (plusFill J u.val x) : V ⧸ S) = Submodule.Quotient.mk x
    apply (Submodule.Quotient.eq S).mpr
    refine ⟨u.val x - x, ?_⟩
    change plusProjection J (u.val x - x) =
      (plusProjection J (u.val x) + (x - plusProjection J x)) - x
    rw [map_sub]
    abel
  rw [LinearMap.det_eq_det_mul_det S _ hS, hres, hQ, map_one, mul_one]

theorem parityRatio_coe_polynomial (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    (parityRatio J hJ u hc : ℂ) = LinearMap.det (plusFill J u.val) ^ 2 / LinearMap.det u.val := by
  rw [parityRatio, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    determinant_coe, determinant_coe, determinant_plusFill]

theorem parityNormalized_iff_polynomial (J : Module.End ℂ V) (hJ : J * J = 1)
    (u : (Module.End ℂ V)ˣ) (hc : Commute J (u : Module.End ℂ V)) :
    ParityNormalized J hJ u hc ↔
      LinearMap.det (plusFill J u.val) ^ 2 = LinearMap.det u.val := by
  rw [ParityNormalized, Units.ext_iff, Units.val_one, parityRatio_coe_polynomial,
    div_eq_one_iff_eq (by exact Units.ne_zero (determinant u))]

end Feit.ConductorWidthWeil
