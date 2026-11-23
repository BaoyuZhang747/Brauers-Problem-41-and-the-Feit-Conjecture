import Feit.CyclicAmbientEquivalenceR14

/-! A prescribed normal-group equivalence transports one fixed cyclic
extension before every coefficient response. Its conjugated response uses
the identical scalar function; no extension or return is selected again. -/
noncomputable section
namespace Feit.CyclicNormalEquivalenceTransportR24
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G V U : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (psi : MulAut G) (rho : Representation K G V) (tau : Representation K G U)
  (t : Representation.Equiv tau rho) (E : Representation K (Ambient psi) V)

def extension : Representation K (Ambient psi) U :=
  t.symm.toLinearEquiv.conjRingEquiv.toMonoidHom.comp E

theorem extension_apply (a : Ambient psi) (x : U) :
    extension psi rho tau t E a x = t.symm (E a (t x)) := rfl

def extensionEquiv : Representation.Equiv E (extension psi rho tau t E) :=
  Representation.Equiv.mk t.symm.toLinearEquiv (by
    intro a
    apply LinearMap.ext
    intro x
    change t.symm (E a x) = t.symm (E a (t (t.symm x)))
    exact (congrArg (fun y => t.symm (E a y)) (t.apply_symm_apply x)).symm)

theorem extension_inl (hE : ∀ g, E (SemidirectProduct.inl g) = rho g) (g : G) :
    extension psi rho tau t E (SemidirectProduct.inl g) = tau g := by
  change t.symm.toLinearEquiv.conj (E (SemidirectProduct.inl g)) = tau g
  rw [hE]
  exact Representation.Equiv.conj_apply_self g t.symm

theorem extension_irreducible [IsIrreducible E] :
    IsIrreducible (extension psi rho tau t E) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let q := (extensionEquiv psi rho tau t E).symm
  let F : (extension psi rho tau t E).asModule ≃ₗ[MonoidAlgebra K (Ambient psi)]
      E.asModule := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule _ _ q.toIntertwiningMap) q.bijective
  exact IsSimpleModule.congr F

variable (sigma : K ≃+* K)

def response (S : V ≃ₛₗ[(RingHomClass.toRingHom sigma)] V) : U ≃ₛₗ[(RingHomClass.toRingHom sigma)] U :=
  t.toLinearEquiv.trans (S.trans t.symm.toLinearEquiv)

theorem same_return (S : V ≃ₛₗ[(RingHomClass.toRingHom sigma)] V) (c : Ambient psi → K)
    (hS : ∀ a x, S (E a x) = c a • E a (S x)) (a : Ambient psi) (x : U) :
    response rho tau t sigma S (extension psi rho tau t E a x) =
      c a • extension psi rho tau t E a (response rho tau t sigma S x) := by
  let q := extensionEquiv psi rho tau t E
  have hcompat (y : V) : q (S y) = response rho tau t sigma S (q y) := by
    exact (congrArg (fun z => t.symm (S z)) (t.apply_symm_apply y)).symm
  exact CyclicAmbientEquivalenceR14.same_return psi E (extension psi rho tau t E) q
    (RingHomClass.toRingHom sigma) S.toLinearMap (response rho tau t sigma S).toLinearMap c hcompat hS a x

end Feit.CyclicNormalEquivalenceTransportR24
