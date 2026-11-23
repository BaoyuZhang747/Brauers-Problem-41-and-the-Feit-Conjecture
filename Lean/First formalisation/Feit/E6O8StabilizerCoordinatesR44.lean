import Feit.E6O8OriginalKernelActionR44
import Feit.E6O8ActualFieldQuotientR44

/-! Put the actual O8 kernel action INSIDE the original character stabilizer
A. R43 uses B=P.subgroupOf A; the literal regular semidirect construction
uses H=A cap P. Their canonical equivalence transports the same field
kernel and the same scheme/radical action. In particular A is never
identified with the full regular semidirect group, and no pure graph word
is assumed to fix chi. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8StabilizerCoordinatesR44

variable {V E : Type*} [Group V] [Group E] (rho : E →* MulAut V)
  (A P : Subgroup (V ⋊[rho] E))

def supplementEquiv : P.subgroupOf A ≃* (A ⊓ P : Subgroup (V ⋊[rho] E)) where
  toFun b := ⟨b.val.val, b.val.property, b.property⟩
  invFun h := ⟨⟨h.val, h.property.1⟩, h.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def coordinates : P.subgroupOf A →* V ⋊[rho] E :=
  A.subtype.comp (P.subgroupOf A).subtype

variable (Gamma : Subgroup E) [Gamma.Normal]

def fieldProjection : P.subgroupOf A →* E ⧸ Gamma :=
  (E6O8OriginalKernelCoordinatesR44.fieldProjection rho Gamma (A ⊓ P)).comp
    (supplementEquiv rho A P).toMonoidHom

abbrev fieldKernel : Subgroup (P.subgroupOf A) := (fieldProjection rho A P Gamma).ker

def kernelEquiv : fieldKernel rho A P Gamma ≃*
    E6O8OriginalKernelCoordinatesR44.kernel rho Gamma (A ⊓ P) where
  toFun b := ⟨supplementEquiv rho A P b.val, b.property⟩
  invFun h := ⟨(supplementEquiv rho A P).symm h.val, by
    change E6O8OriginalKernelCoordinatesR44.fieldProjection rho Gamma (A ⊓ P)
      (supplementEquiv rho A P ((supplementEquiv rho A P).symm h.val)) = 1
    rw [MulEquiv.apply_symm_apply]
    exact h.property⟩
  left_inv b := Subtype.ext ((supplementEquiv rho A P).symm_apply_apply b.val)
  right_inv h := Subtype.ext ((supplementEquiv rho A P).apply_symm_apply h.val)
  map_mul' b c := Subtype.ext ((supplementEquiv rho A P).map_mul b.val c.val)

theorem kernel_coordinates (b : fieldKernel rho A P Gamma) :
    E6O8OriginalKernelCoordinatesR44.coordinates rho Gamma (A ⊓ P)
      (kernelEquiv rho A P Gamma b) = coordinates rho A P b.val := rfl

/-- This gives the R43 hNH (and the analogous scalar-centralizer inclusion)
from the literal original subgroup's trivial outer coordinate. -/
theorem subgroup_in_kernel (N : Subgroup A)
    (hNright : ∀ n : N, n.val.val.right = 1) :
    N.subgroupOf (P.subgroupOf A) ≤ fieldKernel rho A P Gamma := by
  intro b hb
  change QuotientGroup.mk' Gamma b.val.val.right = 1
  rw [hNright ⟨b.val, hb⟩, map_one]

variable (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)

def schemeAction : fieldKernel rho A P Gamma →* Aut G :=
  (E6O8OriginalKernelActionR44.action rho Gamma (A ⊓ P) k G I graph hcompat).comp
    (kernelEquiv rho A P Gamma).toMonoidHom

/-- Exact dictionary on the original supplement coordinates used by R43. -/
theorem scheme_dictionary (b : fieldKernel rho A P Gamma) :
    (schemeAction rho A P Gamma k G I graph hcompat b).hom =
      ((Aut.toEnd G).comp I) (coordinates rho A P b.val).left *
        E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph (coordinates rho A P b.val).right :=
  E6O8OriginalKernelActionR44.original_dictionary rho Gamma (A ⊓ P) k G I graph hcompat
    (kernelEquiv rho A P Gamma b)

variable (L : Subgroup V)
  (hgraphP : ∀ e ∈ Gamma, (SemidirectProduct.inr e : V ⋊[rho] E) ∈ P)
  (hinnerP : ∀ v : V, (SemidirectProduct.inl v : V ⋊[rho] E) ∈ P → v ∈ L)
  {U : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G) [Mono i]
  (leviRadical : L → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ l : L, i ≫ (I l.val).hom = (leviRadical l).hom ≫ i)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)

def radicalAction : fieldKernel rho A P Gamma →* Aut U :=
  (E6O8OriginalKernelActionR44.radicalAction rho Gamma (A ⊓ P) k G I graph hcompat
    P L inf_le_right hgraphP hinnerP i leviRadical graphRadical hLevi hGraph).comp
      (kernelEquiv rho A P Gamma).toMonoidHom

theorem radical_square (b : fieldKernel rho A P Gamma) :
    i ≫ (schemeAction rho A P Gamma k G I graph hcompat b).hom =
      (radicalAction rho A P Gamma k G I graph hcompat L hgraphP hinnerP
        i leviRadical graphRadical hLevi hGraph b).hom ≫ i :=
  E6O8OriginalKernelActionR44.original_radical_square rho Gamma (A ⊓ P) k G I graph hcompat
    P L inf_le_right hgraphP hinnerP i leviRadical graphRadical hLevi hGraph
      (kernelEquiv rho A P Gamma b)

theorem scalar_identity (b : fieldKernel rho A P Gamma)
    (hright : (coordinates rho A P b.val).right = 1)
    (hscalar : I (coordinates rho A P b.val).left = 1) :
    schemeAction rho A P Gamma k G I graph hcompat b = 1 :=
  E6ProperLeviO8KernelActionR43.scalar_action rho Gamma
    (E6O8OriginalKernelCoordinatesR44.coordinates rho Gamma (A ⊓ P))
    (E6O8OriginalKernelCoordinatesR44.right_mem rho Gamma (A ⊓ P)) k G I graph hcompat
    (kernelEquiv rho A P Gamma b) hright hscalar

end Feit.E6O8StabilizerCoordinatesR44
