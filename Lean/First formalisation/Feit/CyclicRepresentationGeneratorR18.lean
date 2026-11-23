import Feit.CyclicAutomorphismRepresentationR14

/-! The literal generator of an existing semidirect-product representation
has the automorphism period and conjugates its original restriction. -/
noncomputable section
namespace Feit.CyclicRepresentationGeneratorR18
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (phi : MulAut G)

theorem generator_power : generatorElement phi ^ orderOf phi = 1 := by
  have h := congrArg (fun a : normal phi => (a : Ambient phi))
    (powerElement_eq_one phi)
  change generatorElement phi ^ orderOf (generator phi) = 1 at h
  rwa [generator_order] at h

variable (rho : Representation K G V) (E : Representation K (Ambient phi) V)

theorem covariance (hrest : ∀ g, E (SemidirectProduct.inl g) = rho g) (g : G) :
    (E.asGroupHom (generatorElement phi)).val * rho g *
        (E.asGroupHom (generatorElement phi)).inv = rho (phi g) := by
  have hc := congrArg (fun a : normal phi => (a : Ambient phi))
    (conjugation_generator phi g)
  change generatorElement phi * SemidirectProduct.inl g *
    (generatorElement phi)⁻¹ = SemidirectProduct.inl (phi g) at hc
  have hm := congrArg E hc
  rw [map_mul, map_mul, hrest g, hrest (phi g)] at hm
  exact hm

theorem period : E.asGroupHom (generatorElement phi) ^ orderOf phi = 1 := by
  rw [← map_pow, generator_power, map_one]

end Feit.CyclicRepresentationGeneratorR18
