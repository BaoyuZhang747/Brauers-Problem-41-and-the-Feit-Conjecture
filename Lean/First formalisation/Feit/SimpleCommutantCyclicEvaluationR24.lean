import Feit.CommutantRangeIntertwiningR24
import Feit.SimpleCommutantConstituentR24
import Feit.MatrixComponentCharacterProjectorR19

/-! A full simple commutant makes the ambient representation isotypic of the
already chosen primitive range. Literal evaluation then identifies the whole
prescribed cyclic extension with a trivial multiplicity space tensored with
that one range extension. Neither isotypy nor a character multiple is assumed. -/

noncomputable section
open scoped TensorProduct
namespace Feit.SimpleCommutantCyclicEvaluationR24
open Representation PrimitiveIdempotentR2
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {G V A : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Ring A] [IsSimpleRing A]
  (rho : Representation ℂ G V) (Phi : A ≃+* IntertwiningMap rho rho)
  (pi : A) (hpi : IsPrimitive pi)

include hpi in
set_option backward.isDefEq.respectTransparency false in
theorem isIsotypicOfType_selected_range :
    IsIsotypicOfType (MonoidAlgebra ℂ G) rho.asModule
      (Phi pi).range.toRepresentation.asModule := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  intro m hm
  letI : Module ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    RestrictScalars.module ℂ (MonoidAlgebra ℂ G) m
  let tau : Representation ℂ G (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    Representation.ofModule (k := ℂ) (G := G) m
  let f := Feit.submoduleIntertwiner rho m
  have hinj : Function.Injective f := Feit.submoduleIntertwiner_injective rho m
  letI : Representation.IsIrreducible (k := ℂ)
      (V := RestrictScalars ℂ (MonoidAlgebra ℂ G) m) tau :=
    (Representation.isSimpleModule_iff_irreducible_ofModule m).mp hm
  have hf : f ≠ 0 := by
    haveI : Nontrivial m := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) m
    obtain ⟨x, hx⟩ := exists_ne (0 : m)
    intro hz
    have hfx : f ((RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m).symm x) = f 0 := by
      rw [hz]
      rfl
    have hx0 := hinj hfx
    apply hx
    simpa using congrArg (RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m) hx0
  obtain ⟨a, t, ht⟩ := SimpleCommutantConstituentR24.exists_equiv_selected_range
    (K := ℂ) (U := RestrictScalars ℂ (MonoidAlgebra ℂ G) m) rho Phi pi hpi tau f hf
  exact ⟨(Feit.ofModuleAsModuleEquiv (G := G) (M := m)).symm.trans
    (LinearEquiv.ofBijective
      (IntertwiningMap.equivLinearMapAsModule tau (Phi pi).range.toRepresentation
        t.toIntertwiningMap) t.bijective)⟩

include hpi in
theorem character_eq_finrank_multiple :
    rho.character = fun g =>
      (Module.finrank ℂ (IntertwiningMap (Phi pi).range.toRepresentation rho) : ℂ) *
        (Phi pi).range.toRepresentation.character g := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  letI := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv rho Phi pi hpi
  obtain ⟨m, hm⟩ := Feit.exists_character_multiple_of_isIsotypicOfType
    (Phi pi).range.toRepresentation rho (isIsotypicOfType_selected_range rho Phi pi hpi)
  have hd := Feit.finrank_intertwining_of_character_multiple
    (Phi pi).range.toRepresentation rho m hm
  rw [← hd] at hm
  exact hm

include hpi in
theorem evaluation_bijective :
    Function.Bijective (Feit.isotypicEvaluation (Phi pi).range.toRepresentation rho) := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  letI := SimplePrimitiveRangeEquivalenceR18.range_irreducible_of_ringEquiv rho Phi pi hpi
  exact Feit.isotypicEvaluation_bijective_of_character_multiple
    (Phi pi).range.toRepresentation rho
    (Module.finrank ℂ (IntertwiningMap (Phi pi).range.toRepresentation rho))
    (character_eq_finrank_multiple rho Phi pi hpi)

variable (C : (Module.End ℂ V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
  (psi : MulAut G) (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1)

def evaluationEquiv : Representation.Equiv
    (Representation.tprod
      (Representation.trivial ℂ (Ambient psi)
        (IntertwiningMap (Phi pi).range.toRepresentation rho))
      (CommutantRangeExtensionR18.extension rho C hcomm psi hcov hpow (Phi pi)))
    (representation psi rho C hcov hpow) := by
  let q := LinearEquiv.ofBijective
    (Feit.isotypicEvaluation (Phi pi).range.toRepresentation rho)
    (evaluation_bijective rho Phi pi hpi)
  refine CyclicAmbientEquivalenceR14.equiv psi _ _ q ?_ ?_
  · intro g x
    have h : q.toLinearMap.comp
        ((Representation.tprod
          (Representation.trivial ℂ (Ambient psi)
            (IntertwiningMap (Phi pi).range.toRepresentation rho))
          (CommutantRangeExtensionR18.extension rho C hcomm psi hcov hpow (Phi pi)))
            (SemidirectProduct.inl g)) =
        (representation psi rho C hcov hpow (SemidirectProduct.inl g)).comp
          q.toLinearMap := by
      apply TensorProduct.ext'
      intro f v
      change f (CommutantRangeExtensionR18.extension rho C hcomm psi hcov hpow
        (Phi pi) (SemidirectProduct.inl g) v) =
          representation psi rho C hcov hpow (SemidirectProduct.inl g) (f v)
      rw [CommutantRangeExtensionR18.extension_inl, representation_inl]
      exact IntertwiningMap.isIntertwining (Phi pi).range.toRepresentation rho f g v
    exact LinearMap.congr_fun h x
  · intro x
    have hg (v : LinearMap.range (Phi pi).toLinearMap) :
        CommutantRangeExtensionR18.extension rho C hcomm psi hcov hpow (Phi pi)
          (generatorElement psi) v =
            (CommutantRangeExtensionR18.rangeOperator rho C hcomm (Phi pi)).val v := by
      apply Subtype.ext
      exact CommutantRangeExtensionR18.extension_generator_apply
        rho C hcomm psi hcov hpow (Phi pi) v
    have h : q.toLinearMap.comp
        ((Representation.tprod
          (Representation.trivial ℂ (Ambient psi)
            (IntertwiningMap (Phi pi).range.toRepresentation rho))
          (CommutantRangeExtensionR18.extension rho C hcomm psi hcov hpow (Phi pi)))
            (generatorElement psi)) =
        (representation psi rho C hcov hpow (generatorElement psi)).comp
          q.toLinearMap := by
      apply TensorProduct.ext'
      intro f v
      change f (CommutantRangeExtensionR18.extension rho C hcomm psi hcov hpow
        (Phi pi) (generatorElement psi) v) =
          representation psi rho C hcov hpow (generatorElement psi) (f v)
      rw [hg, representation_generator]
      exact (CommutantRangeIntertwiningR24.intertwines_rangeOperator
        rho C hcomm (Phi pi) (hpi.idempotent.map Phi) f v).symm
    exact LinearMap.congr_fun h x

theorem evaluationEquiv_tmul
    (f : IntertwiningMap (Phi pi).range.toRepresentation rho)
    (x : LinearMap.range (Phi pi).toLinearMap) :
    evaluationEquiv rho Phi pi hpi C hcomm psi hcov hpow (f ⊗ₜ[ℂ] x) = f x := rfl

end Feit.SimpleCommutantCyclicEvaluationR24
