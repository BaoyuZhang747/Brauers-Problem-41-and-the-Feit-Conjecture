import Feit.HeckeCornerOriginalRangeR18
import Feit.HeckeLocalPrimitiveExtensionR18

/-! The constructed nested constituent extension is transported to the literal
range of its original operator. The comparison preserves the original values,
so the prescribed generator and same-component copy maps retain Q and Phi(B^-1).
No range equivalence or global matrix decomposition is supplied. -/

noncomputable section
namespace Feit.HeckeOriginalPrimitiveExtensionR18
open Representation PrimitiveIdempotentR2 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14 HeckeLocalCornerCorrectionR18

variable {K G V H : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Ring H] [Algebra K H] (rho : Representation K G V)
  (Phi : H ≃ₐ[K] IntertwiningMap rho rho) (e : H) (he : IsIdempotentElem e)

/-- The actual comparison is constructed from the two corner support equations. -/
def rangeEquiv (p : he.Corner) : Representation.Equiv
    (cornerAction rho Phi e he p).range.toRepresentation
    (Phi p.val).range.toRepresentation :=
  Classical.choose (HeckeCornerOriginalRangeR18.exists_range_equiv rho Phi e he p)

theorem rangeEquiv_apply (p : he.Corner)
    (x : LinearMap.range (cornerAction rho Phi e he p).toLinearMap) :
    (rangeEquiv rho Phi e he p x : V) = (x.val : V) :=
  Classical.choose_spec
    (HeckeCornerOriginalRangeR18.exists_range_equiv rho Phi e he p) x

theorem rangeEquiv_symm_apply (p : he.Corner)
    (x : LinearMap.range (Phi p.val).toLinearMap) :
    (((rangeEquiv rho Phi e he p).symm x).val : V) = (x : V) := by
  have hx := rangeEquiv_apply rho Phi e he p ((rangeEquiv rho Phi e he p).symm x)
  exact hx.symm.trans (congrArg (fun y : LinearMap.range (Phi p.val).toLinearMap =>
    (y : V)) ((rangeEquiv rho Phi e he p).right_inv x))

variable (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
  (hQ : ∀ a : H,
    Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (psi : MulAut G)
  (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g))
  (hQr : Q ^ orderOf psi = 1) (hBr : B ^ orderOf psi = 1)

local notation "Nested" =>
  HeckeLocalPrimitiveExtensionR18.extension rho Phi e he Q delta hQ B hinner
    psi hcov hQr hBr

/-- Transport the SAME prescribed extension to the original operator range. -/
def extension (p : he.Corner) :
    Representation K (Ambient psi) (LinearMap.range (Phi p.val).toLinearMap) :=
  (rangeEquiv rho Phi e he p).toLinearEquiv.conjRingEquiv.toMonoidHom.comp ((Nested) p)

local notation "Ext" => extension rho Phi e he Q delta hQ B hinner psi hcov hQr hBr

theorem extension_apply (p : he.Corner) (g : Ambient psi)
    (x : LinearMap.range (Phi p.val).toLinearMap) :
    (Ext) p g x = rangeEquiv rho Phi e he p
      ((Nested) p g ((rangeEquiv rho Phi e he p).symm x)) := rfl

/-- The constructed comparison intertwines the entire cyclic extension. -/
def extensionEquiv (p : he.Corner) : Representation.Equiv ((Nested) p) ((Ext) p) :=
  Representation.Equiv.mk (rangeEquiv rho Phi e he p).toLinearEquiv (by
    intro g
    apply LinearMap.ext
    intro x
    change rangeEquiv rho Phi e he p ((Nested) p g x) =
      rangeEquiv rho Phi e he p
        ((Nested) p g ((rangeEquiv rho Phi e he p).symm (rangeEquiv rho Phi e he p x)))
    exact congrArg (fun y => rangeEquiv rho Phi e he p ((Nested) p g y))
      ((rangeEquiv rho Phi e he p).left_inv x).symm)

theorem extension_inl (p : he.Corner) (g : G) :
    (Ext) p (SemidirectProduct.inl g) = (Phi p.val).range.toRepresentation g := by
  change (rangeEquiv rho Phi e he p).toLinearEquiv.conj
    ((Nested) p (SemidirectProduct.inl g)) = _
  rw [HeckeLocalPrimitiveExtensionR18.extension_inl]
  exact Representation.Equiv.conj_apply_self g (rangeEquiv rho Phi e he p)

/-- The value lies in the literal original range and uses the original Q and B. -/
theorem extension_generator_apply (p : he.Corner)
    (x : LinearMap.range (Phi p.val).toLinearMap) :
    ((Ext) p (generatorElement psi) x : V) =
      Q.val (Phi B.inv.val (x : V)) := by
  rw [extension_apply]
  calc
    (rangeEquiv rho Phi e he p
        ((Nested) p (generatorElement psi) ((rangeEquiv rho Phi e he p).symm x)) : V) =
        (((Nested) p (generatorElement psi)
          ((rangeEquiv rho Phi e he p).symm x)).val : V) :=
      rangeEquiv_apply rho Phi e he p _
    _ = Q.val (Phi B.inv.val (((rangeEquiv rho Phi e he p).symm x).val : V)) :=
      HeckeLocalPrimitiveExtensionR18.extension_generator_apply
        rho Phi e he Q delta hQ B hinner psi hcov hQr hBr p _
    _ = Q.val (Phi B.inv.val (x : V)) :=
      congrArg (fun y : V => Q.val (Phi B.inv.val y))
        (rangeEquiv_symm_apply rho Phi e he p x)

variable [Finite G] [NeZero (Nat.card G : K)]

theorem extension_irreducible (p : he.Corner) (hp : IsPrimitive p) :
    Representation.IsIrreducible ((Ext) p) := by
  letI : Representation.IsIrreducible ((Nested) p) :=
    HeckeLocalPrimitiveExtensionR18.extension_irreducible
      rho Phi e he Q delta hQ B hinner psi hcov hQr hBr p hp
  let t := extensionEquiv rho Phi e he Q delta hQ B hinner psi hcov hQr hBr p
  let f : ((Nested) p).asModule ≃ₗ[MonoidAlgebra K (Ambient psi)] ((Ext) p).asModule :=
    { toLinearMap := IntertwiningMap.equivLinearMapAsModule _ _ t.toIntertwiningMap
      invFun := t.symm
      left_inv := t.left_inv
      right_inv := t.right_inv }
  let o : Subrepresentation ((Nested) p) ≃o Subrepresentation ((Ext) p) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := (Nested) p)).trans
      ((Submodule.orderIsoMapComap f).trans
        (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := (Ext) p)).symm)
  exact o.isSimpleOrder_iff.mp inferInstance

variable [IsSimpleRing he.Corner]

/-- The actual cross-corner equivalence now acts on both original ranges. -/
theorem exists_copy_equivalence (p q : he.Corner)
    (hp : IsPrimitive p) (hq : IsPrimitive q) :
    ∃ u : he.Corner, q * u * p ≠ 0 ∧
      ∃ t : Representation.Equiv ((Ext) p) ((Ext) q),
        ∀ x, (t x : V) = Phi q.val (Phi u.val (x : V)) := by
  obtain ⟨u, hu, t, ht⟩ :=
    HeckeLocalPrimitiveExtensionR18.exists_copy_equivalence
      rho Phi e he Q delta hQ B hinner psi hcov hQr hBr p q hp hq
  let v := (extensionEquiv rho Phi e he Q delta hQ B hinner psi hcov hQr hBr p).symm.trans
    (t.trans (extensionEquiv rho Phi e he Q delta hQ B hinner psi hcov hQr hBr q))
  refine ⟨u, hu, v, ?_⟩
  intro x
  change (rangeEquiv rho Phi e he q (t ((rangeEquiv rho Phi e he p).symm x)) : V) = _
  calc
    (rangeEquiv rho Phi e he q (t ((rangeEquiv rho Phi e he p).symm x)) : V) =
        ((t ((rangeEquiv rho Phi e he p).symm x)).val : V) :=
      rangeEquiv_apply rho Phi e he q _
    _ = Phi q.val (Phi u.val (((rangeEquiv rho Phi e he p).symm x).val : V)) := ht _
    _ = Phi q.val (Phi u.val (x : V)) :=
      congrArg (fun y : V => Phi q.val (Phi u.val y))
        (rangeEquiv_symm_apply rho Phi e he p x)

end Feit.HeckeOriginalPrimitiveExtensionR18
