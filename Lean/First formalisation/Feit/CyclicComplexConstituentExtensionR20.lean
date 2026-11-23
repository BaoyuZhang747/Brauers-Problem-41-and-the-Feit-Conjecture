import Feit.CyclicAutomorphismRepresentationR14
import Feit.IntegralReduction
import Feit.WreathTensorIrreducibility

/-! Transport the scalar extension of the SAME cyclic representation onto a
specified complex constituent carrier. The chosen restriction equivalence
determines the entire extension and its literal generator value. Irreducibility
follows from the restriction, without dimension or finiteness assumptions.
No semilinear return across the coefficient embedding is asserted. -/

noncomputable section
namespace Feit.CyclicComplexConstituentExtensionR20
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open scoped TensorProduct

variable {K G V W : Type*} [Field K] [Algebra K ℂ] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  (phi : MulAut G) (R : Representation K (Ambient phi) V)
  (tau : Representation K G V) (sigma : Representation ℂ G W)
  (e : Representation.Equiv sigma (IntegralReduction.baseChange (k := ℂ) tau))

/-- The whole scalar-extended representation on the specified complex carrier. -/
def extension : Representation ℂ (Ambient phi) W :=
  e.symm.toLinearEquiv.conjRingEquiv.toMonoidHom.comp
    (IntegralReduction.baseChange (k := ℂ) R)

theorem extension_apply (a : Ambient phi) (x : W) :
    extension phi R tau sigma e a x =
      e.symm (IntegralReduction.baseChange (k := ℂ) R a (e x)) := rfl

/-- The original prescribed generator is transported by the SAME comparison. -/
theorem extension_generator_apply (x : W) :
    extension phi R tau sigma e (generatorElement phi) x =
      e.symm ((R (generatorElement phi)).baseChange ℂ (e x)) := rfl

theorem extension_generator_tmul (a : ℂ) (v : V) :
    extension phi R tau sigma e (generatorElement phi) (e.symm (a ⊗ₜ[K] v)) =
      e.symm (a ⊗ₜ[K] R (generatorElement phi) v) := by
  change e.symm (IntegralReduction.baseChange (k := ℂ) R (generatorElement phi)
    (e (e.symm (a ⊗ₜ[K] v)))) = _
  have hcancel : e (e.symm (a ⊗ₜ[K] v)) = a ⊗ₜ[K] v := e.right_inv _
  exact congrArg (fun z =>
    e.symm (IntegralReduction.baseChange (k := ℂ) R (generatorElement phi) z)) hcancel

variable (hrest : ∀ g, R (SemidirectProduct.inl g) = tau g)

include hrest in
theorem extension_inl (g : G) :
    extension phi R tau sigma e (SemidirectProduct.inl g) = sigma g := by
  change e.symm.toLinearEquiv.conj ((R (SemidirectProduct.inl g)).baseChange ℂ) = _
  rw [hrest g]
  exact Representation.Equiv.conj_apply_self g e.symm

include hrest in
theorem restriction_eq :
    (extension phi R tau sigma e).comp
      (SemidirectProduct.inl : G →* Ambient phi) = sigma :=
  MonoidHom.ext (extension_inl phi R tau sigma e hrest)

include hrest in
theorem extension_irreducible [Representation.IsIrreducible sigma] :
    Representation.IsIrreducible (extension phi R tau sigma e) := by
  have hres := restriction_eq phi R tau sigma e hrest
  letI : Representation.IsIrreducible ((extension phi R tau sigma e).comp
      (SemidirectProduct.inl : G →* Ambient phi)) := hres.symm ▸ inferInstance
  exact WreathTensor.irreducible_of_comp (extension phi R tau sigma e)
    (SemidirectProduct.inl : G →* Ambient phi)

end Feit.CyclicComplexConstituentExtensionR20
