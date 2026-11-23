import Feit.E6O8OriginalKernelActionR44

/-! Original O8 normal-point covariance. The actual kernel action constructed
from regular-inner and graph scheme automorphisms agrees with the literal
finite actor coordinates on the original normal group. The proof uses the
SAME regular embedding, its rational-point inclusion, and its two scheme
squares. No section from regular to derived points, point-density argument,
or already-equivariant normal inclusion is assumed. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8OriginalPointCovarianceR44
open AlgebraicSchemeActionR8 E6O8OriginalKernelCoordinatesR44
open GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12

variable {V E : Type*} [Group V] [Group E] (rho : E →* MulAut V)
  (Gamma : Subgroup E) [Gamma.Normal] (H : Subgroup (V ⋊[rho] E))
  (k : Type) [Field k]
  (G Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)
  (regularPoints : V →* (base k ⟶ Greg.X))
  (regularGraph : Gamma →* Aut Greg)
  (hinner : ∀ v : V, (I v).hom ≫ ireg =
    ireg ≫ innerEnd k Greg (regularPoints v))
  (hgraph : ∀ g : Gamma, (graph g).hom ≫ ireg = ireg ≫ (regularGraph g).hom)
  (hgraphPoints : ∀ (g : Gamma) (v : V),
    pointAut k (regularGraph g) (regularPoints v) = regularPoints (rho g.val v))
  (N : Subgroup V) (eta : N →* (base k ⟶ G.X))
  (heta : ∀ n : N, eta n ≫ ireg.hom.hom = regularPoints n.val)
  (actor : kernel rho Gamma H →* MulAut N)
  (hactor : ∀ (b : kernel rho Gamma H) (n : N),
    (actor b n).val = b.val.val.left * rho b.val.val.right n.val * b.val.val.left⁻¹)

include hinner hgraph hgraphPoints heta hactor in
/-- This is the normal-point covariance hK of the constructed R41 fibre
action, derived for the actual original kernel and original finite actor. -/
theorem point_covariance (b : kernel rho Gamma H) (n : N) :
    eta n ≫ (E6O8OriginalKernelActionR44.action rho Gamma H k G I graph hcompat b).hom.hom.hom =
      eta (actor b n) := by
  let v : V := b.val.val.left
  let g : Gamma := ⟨b.val.val.right, right_mem rho Gamma H b⟩
  have hk := congrArg (fun f : Aut G => f.hom.hom.hom)
    (E6ProperLeviO8KernelActionR43.kernelAction_apply rho Gamma
      (coordinates rho Gamma H) (right_mem rho Gamma H) k G I graph hcompat b)
  change (E6O8OriginalKernelActionR44.action rho Gamma H k G I graph hcompat b).hom.hom.hom =
    (graph g).hom.hom.hom ≫ (I v).hom.hom.hom at hk
  have hi := congrArg (fun f : G ⟶ Greg => f.hom.hom) (hinner v)
  change (I v).hom.hom.hom ≫ ireg.hom.hom =
    ireg.hom.hom ≫ (innerEnd k Greg (regularPoints v)).hom.hom at hi
  have hg := congrArg (fun f : G ⟶ Greg => f.hom.hom) (hgraph g)
  change (graph g).hom.hom.hom ≫ ireg.hom.hom =
    ireg.hom.hom ≫ (regularGraph g).hom.hom.hom at hg
  apply (cancel_mono ireg.hom.hom).mp
  rw [hk]
  calc
    (eta n ≫ ((graph g).hom.hom.hom ≫ (I v).hom.hom.hom)) ≫ ireg.hom.hom =
        ((eta n ≫ (graph g).hom.hom.hom) ≫ ireg.hom.hom) ≫
          (innerEnd k Greg (regularPoints v)).hom.hom := by
      simp only [Category.assoc, hi]
    _ = ((eta n ≫ ireg.hom.hom) ≫ (regularGraph g).hom.hom.hom) ≫
          (innerEnd k Greg (regularPoints v)).hom.hom := by
      simpa only [Category.assoc] using congrArg
        (fun f : G.X ⟶ Greg.X => (eta n ≫ f) ≫
          (innerEnd k Greg (regularPoints v)).hom.hom) hg
    _ = pointEnd k (innerEnd k Greg (regularPoints v))
          (pointAut k (regularGraph g) (regularPoints n.val)) := by
      rw [heta]
      rfl
    _ = regularPoints v * regularPoints (rho g.val n.val) * (regularPoints v)⁻¹ := by
      rw [hgraphPoints, innerEnd_point]
    _ = regularPoints (v * rho g.val n.val * v⁻¹) := by
      rw [map_mul, map_mul, map_inv]
    _ = regularPoints (actor b n).val := by rw [hactor]
    _ = eta (actor b n) ≫ ireg.hom.hom := (heta _).symm

end Feit.E6O8OriginalPointCovarianceR44
