import Feit.CyclicIrreducibleExtension
import Feit.ModularCyclicExtensionScalar
import Feit.CyclicRepresentationGeneratorR18

/-! The faithful order-six manuscript's prescribed-operator gluing step.
The SAME representation R of the regular group and its already-constructed
normal/field extension U share the literal irreducible normal restriction.
Character invariance of R supplies J. Retained Schur scalar uniqueness then
forces U's generator T to implement the field action on all of R; its actual
period constructs P on the regular/field semidirect product. This is an
intermediate producer: the original caller must supply U from odd duality,
not assume the final full extension or its common Galois return. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalRegularGlueR48
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {H V : Type} [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N : Subgroup H) [N.Normal]
  (R : Representation ℂ H V) [IsIrreducible (R.comp N.subtype)]
  (phi : MulAut H) (phiN : MulAut N)
  (hphi : ∀ n : N, phi (n : H)=(phiN n : H))
  (horder : orderOf phi=orderOf phiN)
  (U : Representation ℂ (Ambient phiN) V)
  (hU : ∀ n : N, U (SemidirectProduct.inl n)=R (n : H))
  (hfixed : ∀ g : H, R.character (phi g)=R.character g)

include hphi hU hfixed in
theorem original_prescribed_generator_covariance :
    ∀ g : H,
      (U.asGroupHom (generatorElement phiN)).val * R g *
        (U.asGroupHom (generatorElement phiN)).inv=R (phi g) := by
  letI : IsIrreducible R := CyclicIrreducibleExtension.irreducible_of_restriction N R
  have hchar : R.character=Representation.character (R.comp phi.toMonoidHom) := by
    funext g
    exact (hfixed g).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    R (R.comp phi.toMonoidHom) hchar
  let J := LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  let T := U.asGroupHom (generatorElement phiN)
  have hJ (g : H) : J * R.asGroupHom g * J⁻¹=R.asGroupHom (phi g) := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    change e.toLinearEquiv (R g (e.toLinearEquiv.symm v))=R (phi g) v
    have he := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g)
      (e.toLinearEquiv.symm v)
    change e.toLinearEquiv (R g (e.toLinearEquiv.symm v))=
      R (phi g) (e.toLinearEquiv (e.toLinearEquiv.symm v)) at he
    simpa only [e.toLinearEquiv.apply_symm_apply] using he
  have hT (n : N) : T * R.asGroupHom (n : H) * T⁻¹=R.asGroupHom (phi (n : H)) := by
    apply Units.ext
    have hh := CyclicRepresentationGeneratorR18.covariance phiN (R.comp N.subtype) U hU n
    change T.val * R (n : H) * T.inv=R (phi (n : H))
    rw [hphi]
    exact hh
  have hcomm (n : N) : Commute (T⁻¹ * J) (Representation.asGroupHom (R.comp N.subtype) n) := by
    have he : J * R.asGroupHom (n : H) * J⁻¹=T * R.asGroupHom (n : H) * T⁻¹ :=
      (hJ n).trans (hT n).symm
    have hc := congrArg (fun z => T⁻¹ * z * J) he
    change (T⁻¹ * J) * R.asGroupHom (n : H)=R.asGroupHom (n : H) * (T⁻¹ * J)
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hc
  obtain ⟨c,hc⟩ := ModularCyclicExtension.scalar_unit_of_commutes
    (R.comp N.subtype) (T⁻¹ * J) hcomm
  have hJscalar : J=T * ModularCyclicExtension.scalarUnit c := by
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using congrArg (fun z => T*z) hc
  intro g
  have hcov : T * R.asGroupHom g * T⁻¹=R.asGroupHom (phi g) := by
    calc
      _ = T * (ModularCyclicExtension.scalarUnit c * R.asGroupHom g *
          (ModularCyclicExtension.scalarUnit c)⁻¹) * T⁻¹ := by
        rw [(ModularCyclicExtension.scalarUnit_commute c (R.asGroupHom g)).eq]
        group
      _ = (T * ModularCyclicExtension.scalarUnit c) * R.asGroupHom g *
          (T * ModularCyclicExtension.scalarUnit c)⁻¹ := by group
      _ = _ := by rw [← hJscalar]; exact hJ g
  exact congrArg Units.val hcov

include hphi horder hU hfixed in
/-- P retains R and the exact already chosen normal/field generator. -/
theorem original_regular_extension :
    ∃ P : Representation ℂ (Ambient phi) V,
      (∀ g : H, P (SemidirectProduct.inl g)=R g) ∧
      P (generatorElement phi)=U (generatorElement phiN) ∧
      IsIrreducible P := by
  let T := U.asGroupHom (generatorElement phiN)
  have hcov := original_prescribed_generator_covariance N R phi phiN hphi U hU hfixed
  have hperiod : T^orderOf phi=1 := by
    rw [horder]
    exact CyclicRepresentationGeneratorR18.period phiN U
  let P := CyclicAutomorphismRepresentationR14.representation phi R T hcov hperiod
  letI : IsIrreducible R := CyclicIrreducibleExtension.irreducible_of_restriction N R
  exact ⟨P,CyclicAutomorphismRepresentationR14.representation_inl phi R T hcov hperiod,
    CyclicAutomorphismRepresentationR14.representation_generator phi R T hcov hperiod,
    CyclicAutomorphismRepresentationR14.representation_irreducible phi R T hcov hperiod⟩

end Feit.E7OrderSixOriginalRegularGlueR48
