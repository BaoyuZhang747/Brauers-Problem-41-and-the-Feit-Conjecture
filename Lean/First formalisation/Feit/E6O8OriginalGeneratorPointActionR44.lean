import Feit.E6O8OriginalKernelPointActionR44

/-! Original O8 quotient-generator covariance. The corrected generator has
literal coordinates (y,phi), and its scheme map is Int(y)F0. The regular
embedding square and actual Frobenius point action derive its action on N.
F0 is an endomorphism; no inverse Frobenius or algebraic field-group action
is used. Together with OriginalKernelPointAction this supplies hK and ha
to the retained full fibre action on the SAME original normal group. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8OriginalGeneratorPointActionR44
open AlgebraicSchemeActionR8 E6O8StabilizerCoordinatesR44
open E6O8OriginalKernelPointActionR44 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12

variable {V E : Type} [Group V] [Group E] (rho : E →* MulAut V)
  (A P : Subgroup (V ⋊[rho] E)) (N : Subgroup A) [N.Normal]
  (hNright : ∀ n : N, n.val.val.right = 1)
  (k : Type) [Field k] (G Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (I : V →* Aut G) (regularPoints : V →* (base k ⟶ Greg.X))
  (hinner : ∀ v : V, (I v).hom ≫ ireg = ireg ≫ innerEnd k Greg (regularPoints v))
  (F0 : End G) (Freg : End Greg) (phi : E)
  (hFreg : F0 ≫ ireg = ireg ≫ Freg)
  (hpoint : ∀ v : V, pointEnd k Freg (regularPoints v) = regularPoints (rho phi v))
  (eta : N →* (base k ⟶ G.X))
  (heta : ∀ n : N, eta n ≫ ireg.hom.hom = regularPoints n.val.val.left)

include hNright hinner hFreg hpoint heta in
theorem original_generator_point_action (a : P.subgroupOf A) (y : V)
    (hcoord : coordinates rho A P a = (⟨y, phi⟩ : V ⋊[rho] E)) (n : N) :
    eta n ≫ ((Aut.toEnd G) (I y) * F0).hom.hom =
      eta (SkewLeviFiberProduct.action N (P.subgroupOf A) a n) := by
  have hi := congrArg (fun f : G ⟶ Greg => f.hom.hom) (hinner y)
  change (I y).hom.hom.hom ≫ ireg.hom.hom =
    ireg.hom.hom ≫ (innerEnd k Greg (regularPoints y)).hom.hom at hi
  have hf := congrArg (fun f : G ⟶ Greg => f.hom.hom) hFreg
  change F0.hom.hom ≫ ireg.hom.hom = ireg.hom.hom ≫ Freg.hom.hom at hf
  have ha := normal_conjugation_coordinates rho A P N hNright a n
  rw [hcoord] at ha
  change normalCoordinates rho A N hNright
      (SkewLeviFiberProduct.action N (P.subgroupOf A) a n) =
    y * rho phi n.val.val.left * y⁻¹ at ha
  apply (cancel_mono ireg.hom.hom).mp
  change (eta n ≫ (F0.hom.hom ≫ (I y).hom.hom.hom)) ≫ ireg.hom.hom = _
  calc
    _ = ((eta n ≫ ireg.hom.hom) ≫ Freg.hom.hom) ≫
          (innerEnd k Greg (regularPoints y)).hom.hom := by
      simp only [Category.assoc, hi]
      simpa only [Category.assoc] using
        congrArg (fun f : G.X ⟶ Greg.X => eta n ≫ f ≫
          (innerEnd k Greg (regularPoints y)).hom.hom) hf
    _ = pointEnd k (innerEnd k Greg (regularPoints y))
          (pointEnd k Freg (regularPoints n.val.val.left)) := by rw [heta]; rfl
    _ = regularPoints y * regularPoints (rho phi n.val.val.left) * (regularPoints y)⁻¹ := by
      rw [hpoint, innerEnd_point]
    _ = regularPoints (y * rho phi n.val.val.left * y⁻¹) := by
      rw [map_mul, map_mul, map_inv]
    _ = regularPoints (normalCoordinates rho A N hNright
        (SkewLeviFiberProduct.action N (P.subgroupOf A) a n)) := congrArg regularPoints ha.symm
    _ = eta (SkewLeviFiberProduct.action N (P.subgroupOf A) a n) ≫ ireg.hom.hom :=
      (heta _).symm

end Feit.E6O8OriginalGeneratorPointActionR44
