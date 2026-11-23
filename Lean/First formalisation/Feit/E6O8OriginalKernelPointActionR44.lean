import Feit.E6O8OriginalPointCovarianceR44
import Feit.E6O8StabilizerCoordinatesR44

/-! Bind hK to the actual normal group INSIDE the original stabilizer A.
Its trivial outer coordinate embeds it in the regular group V. Transport
the same normal inclusion and finite conjugation action along this actual
range equivalence, apply the already proved point-covariance theorem once,
and transport back. The scheme covariance proof is reused, not repeated.
No abstract finite-actor coordinate identity or normal point covariance is
assumed as a final input. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8OriginalKernelPointActionR44
open AlgebraicSchemeActionR8 E6O8StabilizerCoordinatesR44

variable {V E : Type} [Group V] [Group E] (rho : E →* MulAut V)
  (A P : Subgroup (V ⋊[rho] E)) (N : Subgroup A) [N.Normal]
  (hNright : ∀ n : N, n.val.val.right = 1)

def normalCoordinates : N →* V where
  toFun n := n.val.val.left
  map_one' := rfl
  map_mul' n m := by
    change (n.val.val * m.val.val).left = n.val.val.left * m.val.val.left
    rw [SemidirectProduct.mul_left, hNright n, map_one, MulAut.one_apply]

theorem normalCoordinates_injective : Function.Injective (normalCoordinates rho A N hNright) := by
  intro n m h
  apply Subtype.ext
  apply Subtype.ext
  apply SemidirectProduct.ext
  · exact h
  · rw [hNright n, hNright m]

def normalEquiv : N ≃* (normalCoordinates rho A N hNright).range :=
  MulEquiv.ofBijective (normalCoordinates rho A N hNright).rangeRestrict
    ⟨fun _ _ h => normalCoordinates_injective rho A N hNright (congrArg Subtype.val h),
      (normalCoordinates rho A N hNright).rangeRestrict_surjective⟩

@[simp] theorem normalEquiv_value (n : N) :
    (normalEquiv rho A N hNright n).val = normalCoordinates rho A N hNright n := rfl

/-- Literal semidirect conjugation on the ORIGINAL N; no coordinate-action premise. -/
theorem normal_conjugation_coordinates (a : P.subgroupOf A) (n : N) :
    normalCoordinates rho A N hNright (SkewLeviFiberProduct.action N (P.subgroupOf A) a n) =
      (coordinates rho A P a).left *
        rho (coordinates rho A P a).right (normalCoordinates rho A N hNright n) *
          (coordinates rho A P a).left⁻¹ := by
  change (a.val.val * n.val.val * a.val.val⁻¹).left =
    a.val.val.left * rho a.val.val.right n.val.val.left * a.val.val.left⁻¹
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, hNright n, mul_one, map_inv,
    MulAut.inv_apply, MulEquiv.apply_symm_apply]

variable (Gamma : Subgroup E) [Gamma.Normal]

def rangeActor : E6O8OriginalKernelCoordinatesR44.kernel rho Gamma (A ⊓ P) →*
    MulAut (normalCoordinates rho A N hNright).range :=
  (MulAut.congr (normalEquiv rho A N hNright)).toMonoidHom.comp
    ((SkewLeviFiberProduct.action N (P.subgroupOf A)).comp
      ((fieldKernel rho A P Gamma).subtype.comp (kernelEquiv rho A P Gamma).symm.toMonoidHom))

theorem rangeActor_coordinates
    (b : E6O8OriginalKernelCoordinatesR44.kernel rho Gamma (A ⊓ P))
    (x : (normalCoordinates rho A N hNright).range) :
    (rangeActor rho A P N hNright Gamma b x).val =
      b.val.val.left * rho b.val.val.right x.val * b.val.val.left⁻¹ := by
  change (normalEquiv rho A N hNright
    (SkewLeviFiberProduct.action N (P.subgroupOf A) ((kernelEquiv rho A P Gamma).symm b).val
      ((normalEquiv rho A N hNright).symm x))).val = _
  rw [normalEquiv_value, normal_conjugation_coordinates]
  have hx := congrArg Subtype.val ((normalEquiv rho A N hNright).apply_symm_apply x)
  change normalCoordinates rho A N hNright ((normalEquiv rho A N hNright).symm x) = x.val at hx
  rw [hx]
  rfl

variable (k : Type) [Field k] (G Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)
  (regularPoints : V →* (base k ⟶ Greg.X)) (regularGraph : Gamma →* Aut Greg)
  (hinner : ∀ v : V, (I v).hom ≫ ireg =
    ireg ≫ GroupSchemeInnerEndR12.innerEnd k Greg (regularPoints v))
  (hgraph : ∀ g : Gamma, (graph g).hom ≫ ireg = ireg ≫ (regularGraph g).hom)
  (hgraphPoints : ∀ (g : Gamma) (v : V),
    GroupSchemeFixedPointActionR8.pointAut k (regularGraph g) (regularPoints v) =
      regularPoints (rho g.val v))
  (eta : N →* (base k ⟶ G.X))
  (heta : ∀ n : N, eta n ≫ ireg.hom.hom = regularPoints n.val.val.left)

include hNright hinner hgraph hgraphPoints heta in
/-- The original R43 hK, on the original normal group and literal field kernel. -/
theorem original_kernel_point_action (b : fieldKernel rho A P Gamma) (n : N) :
    eta n ≫ (schemeAction rho A P Gamma k G I graph hcompat b).hom.hom.hom =
      eta (SkewLeviFiberProduct.action N (P.subgroupOf A) b.val n) := by
  let e := normalEquiv rho A N hNright
  let etaR := eta.comp e.symm.toMonoidHom
  have he : ∀ x : (normalCoordinates rho A N hNright).range,
      etaR x ≫ ireg.hom.hom = regularPoints x.val := by
    intro x
    change eta (e.symm x) ≫ ireg.hom.hom = regularPoints x.val
    rw [heta]
    exact congrArg regularPoints (congrArg Subtype.val (e.apply_symm_apply x))
  have h := E6O8OriginalPointCovarianceR44.point_covariance rho Gamma (A ⊓ P)
    k G Greg ireg I graph hcompat regularPoints regularGraph hinner hgraph hgraphPoints
    (normalCoordinates rho A N hNright).range etaR he
    (rangeActor rho A P N hNright Gamma) (rangeActor_coordinates rho A P N hNright Gamma)
    (kernelEquiv rho A P Gamma b) (e n)
  change eta (e.symm (e n)) ≫ (schemeAction rho A P Gamma k G I graph hcompat b).hom.hom.hom =
    eta (e.symm (e (SkewLeviFiberProduct.action N (P.subgroupOf A) b.val (e.symm (e n))))) at h
  simpa only [MulEquiv.symm_apply_apply] using h

end Feit.E6O8OriginalKernelPointActionR44
