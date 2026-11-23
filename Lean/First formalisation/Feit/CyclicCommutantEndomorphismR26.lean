import Feit.HeckeCommutantAmbientRangeR25

/-! A normal intertwiner commuting with the prescribed cyclic operator is an
endomorphism of the same ambient representation. Its conjugate and image
under any prescribed representation equivalence retain their literal values. -/
noncomputable section
namespace Feit.CyclicCommutantEndomorphismR26
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (psi : MulAut G) (rho : Representation K G V) (C : (Module.End K V)ˣ)
  (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1) (f : IntertwiningMap rho rho)
  (hf : Commute C.val f.toLinearMap)

local notation "E" => representation psi rho C hcov hpow

/-- No component or corner is needed to extend this actual endomorphism. -/
def ambientEndomorphism : IntertwiningMap (E) (E) where
  toLinearMap := f.toLinearMap
  isIntertwining' a := by
    apply LinearMap.ext
    intro x
    apply HeckeCommutantAmbientRangeR25.intertwines_of_normal_generator
      psi (E) (E) f.toLinearMap
    · intro g y
      simp only [representation_inl]
      exact IntertwiningMap.isIntertwining rho rho f g y
    · intro y
      simp only [representation_generator]
      exact (congrArg (fun u : Module.End K V => u y) hf.eq).symm

theorem ambientEndomorphism_apply (x : V) :
    ambientEndomorphism psi rho C hcov hpow f hf x = f x := rfl

variable {U : Type*} [AddCommGroup U] [Module K U]
  (T : Representation K (Ambient psi) U) (j : Representation.Equiv T (representation psi rho C hcov hpow))

/-- Conjugate the same endomorphism through the prescribed equivalence. -/
def transportedEndomorphism : IntertwiningMap T T :=
  j.symm.toIntertwiningMap.comp
    ((ambientEndomorphism psi rho C hcov hpow f hf).comp j.toIntertwiningMap)

theorem transportedEndomorphism_apply (x : U) :
    transportedEndomorphism psi rho C hcov hpow f hf T j x = j.symm (f (j x)) := rfl

/-- The transported ambient range maps to the literal normal endomorphism range. -/
theorem transported_range_map :
    (transportedEndomorphism psi rho C hcov hpow f hf T j).range.toSubmodule.map
      j.toLinearMap = LinearMap.range f.toLinearMap := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    refine ⟨j z, ?_⟩
    change f (j z) = j (j.symm (f (j z)))
    exact (Representation.Equiv.apply_symm_apply j _).symm
  · rintro ⟨y, rfl⟩
    refine ⟨transportedEndomorphism psi rho C hcov hpow f hf T j (j.symm y),
      ⟨j.symm y, rfl⟩, ?_⟩
    change j (j.symm (f (j (j.symm y)))) = f y
    rw [Representation.Equiv.apply_symm_apply, Representation.Equiv.apply_symm_apply]

end Feit.CyclicCommutantEndomorphismR26
