import Feit.E8OriginalCuspidalTransferR49
import Feit.ExternalTensor
import Feit.CanonicalMultiplicity

/-! Component cuspidality for the SAME Jordan unipotent character.
GM Remark4.2.1 supplies the actual adjoint external-product model; a chosen
simple factor is placed first and all remaining factors form its complement.
The original proper parabolic radical is U_i times the identity. A fixed
vector in the factor would give fixed pure tensors in the whole model.
The already checked canonical multiplicity injection detects that vector.
No HC induction or tensor irreducibility theory is reconstructed, and no
component cuspidality is supplied as an input. The final theorem composes
this deduction with the actual central-quotient radical transfer, with
epsilon=1 on the SAME Jordan unipotent representation of the centralizer.
-/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E8OriginalComponentCuspidalityR49

variable {A G H V W Z : Type*} [Group A] [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

/-- A proper radical in one actual simple factor has zero fixed space,
deduced from the cuspidality of the SAME adjoint tensor-product model. -/
theorem original_adjoint_component_cuspidality {I J : Type*}
    (rhoA : Representation ℂ A Z)
    (rho : Representation ℂ G V) (tau : Representation ℂ H W)
    [Representation.IsIrreducible tau]
    (e : A ≃* G × H)
    (E : Representation.Equiv rhoA ((externalTensor rho tau).comp e.toMonoidHom))
    (Ua : J → Subgroup A) (U : I → Subgroup G) (select : I → J)
    (hRadical : ∀ i, (Ua (select i)).map e.toMonoidHom =
      (U i).map (MonoidHom.inl G H))
    (hcusp : ∀ j z, (∀ u : Ua j, rhoA (u : A) z = z) → z = 0) :
    ∀ i v, (∀ u : U i, rho (u : G) v = v) → v = 0 := by
  intro i v hv
  have htzero (w : W) : v ⊗ₜ[ℂ] w = 0 := by
    have hback : E.symm (v ⊗ₜ[ℂ] w) = 0 := by
      apply hcusp (select i)
      intro u
      have hu : e (u : A) ∈ (U i).map (MonoidHom.inl G H) := by
        rw [← hRadical i]
        exact ⟨u, u.property, rfl⟩
      obtain ⟨g, hg, hgu⟩ := hu
      have hfixed : ((externalTensor rho tau).comp e.toMonoidHom)
          (u : A) (v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] w := by
        change externalTensor rho tau (e (u : A)) (v ⊗ₜ[ℂ] w) = _
        rw [← hgu]
        change externalTensor rho tau (g, 1) (v ⊗ₜ[ℂ] w) = _
        rw [externalTensor_tmul, hv ⟨g, hg⟩, map_one]
        rfl
      have h := LinearMap.congr_fun
        (E.symm.toIntertwiningMap.isIntertwining' (u : A)) (v ⊗ₜ[ℂ] w)
      change E.symm (((externalTensor rho tau).comp e.toMonoidHom)
        (u : A) (v ⊗ₜ[ℂ] w)) = rhoA (u : A) (E.symm (v ⊗ₜ[ℂ] w)) at h
      rw [hfixed] at h
      exact h.symm
    apply E.symm.injective
    simpa only [Representation.Equiv.toLinearEquiv_apply,
      Representation.Equiv.coe_toIntertwiningMap, map_zero] using hback
  apply canonicalMultiplicityMap_injective tau
  ext w
  change v ⊗ₜ[ℂ] w = (0 : V) ⊗ₜ[ℂ] w
  rw [TensorProduct.zero_tmul]
  exact htzero w

/-- The original Jordan cuspidal realization gives cuspidality of every
chosen simple component through its SAME actual adjoint product model.
The proper-radical maps and representation equivalences are published
structural inputs; neither adjoint nor component cuspidality is assumed. -/
theorem original_jordan_component_cuspidality
    {C X I J : Type*} [Group C] [AddCommGroup X] [Module ℂ X]
    (pi : C →* A) (Uc : J → Subgroup C) (Ua : J → Subgroup A)
    (hUa : ∀ j, (Uc j).map pi = Ua j)
    (lambda : Representation ℂ C X) (rhoA : Representation ℂ A Z)
    (Ecentral : Representation.Equiv lambda
      (WreathTensor.scalarTwist (1 : C →* ℂˣ) (rhoA.comp pi)))
    (hcusp : ∀ j x, (∀ u : Uc j, lambda (u : C) x = x) → x = 0)
    (rho : Representation ℂ G V) (tau : Representation ℂ H W)
    [Representation.IsIrreducible tau]
    (e : A ≃* G × H)
    (Eproduct : Representation.Equiv rhoA ((externalTensor rho tau).comp e.toMonoidHom))
    (U : I → Subgroup G) (select : I → J)
    (hRadical : ∀ i, (Ua (select i)).map e.toMonoidHom =
      (U i).map (MonoidHom.inl G H)) :
    ∀ i v, (∀ u : U i, rho (u : G) v = v) → v = 0 := by
  have hAdjoint := E8OriginalCuspidalTransferR49.original_cuspidality_to_adjoint
    pi Uc Ua hUa (1 : C →* ℂˣ) (fun _ _ => rfl) rhoA lambda Ecentral hcusp
  exact original_adjoint_component_cuspidality rhoA rho tau e Eproduct
    Ua U select hRadical hAdjoint

#check original_adjoint_component_cuspidality
#check original_jordan_component_cuspidality
end Feit.E8OriginalComponentCuspidalityR49
