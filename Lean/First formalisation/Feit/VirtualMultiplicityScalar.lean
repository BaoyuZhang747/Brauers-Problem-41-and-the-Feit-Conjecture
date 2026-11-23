import Feit.VirtualMultiplicity

/-! Literal scalar actions on the genuine quotient Hom representation. -/

noncomputable section
namespace Feit.VirtualMultiplicity

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal]
  (R : Representation K G V) (S : Representation K G W)

theorem scalar_inverse (g : G) (a : Kˣ)
    (hR : R g = (a : K) • (1 : Module.End K V)) :
    R g⁻¹ = ((a : K)⁻¹) • (1 : Module.End K V) := by
  apply LinearMap.ext
  intro v
  have hp : R g * R g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hv := congrArg (fun T : Module.End K V => T v) hp
  rw [hR] at hv
  change (a : K) • (R g⁻¹ v) = v at hv
  change R g⁻¹ v = (a : K)⁻¹ • v
  calc
    _ = (a : K)⁻¹ • ((a : K) • R g⁻¹ v) := by simp
    _ = _ := congrArg (fun x => (a : K)⁻¹ • x) hv

/-- A trivial action on the target and scalar action on the source give the
inverse scalar on the actual normal intertwiner space. -/
theorem representation_scalar (g : G) (a : Kˣ)
    (hR : R g = (a : K) • (1 : Module.End K V)) (hS : S g = 1) :
    representation N R S (QuotientGroup.mk' N g) =
      ((a : K)⁻¹) • (1 : Module.End K (Space N R S)) := by
  apply LinearMap.ext
  intro f
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change representation N R S (QuotientGroup.mk' N g) f v = (a : K)⁻¹ • f v
  rw [representation_mk, scalar_inverse R g a hR, hS]
  simp

theorem determinant_representation_scalar [FiniteDimensional K V] [FiniteDimensional K W]
    (g : G) (a : Kˣ)
    (hR : R g = (a : K) • (1 : Module.End K V)) (hS : S g = 1) :
    LinearMap.det (representation N R S (QuotientGroup.mk' N g)) =
      (a : K)⁻¹ ^ Module.finrank K (Space N R S) := by
  rw [representation_scalar N R S g a hR hS, LinearMap.det_smul]
  simp

end Feit.VirtualMultiplicity
