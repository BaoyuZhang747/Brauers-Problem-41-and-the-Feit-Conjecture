import Feit.E6O7OriginalFieldCorrectionR44
import Feit.E6O8OriginalNormalInputsR44

/-! The fixed regular lift represents the SAME inner GROUP-SCHEME action,
not just the same automorphism of finite N. Equality in the actual adjoint
quotient makes the regular-point difference scalar. The registered scalar
kernel acts trivially by regular inner scheme automorphisms; the regular
embedding and monic cancellation then identify its derived action with
Int(u). The literal positive field representative is consequently F0.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7RegularLiftSchemeActionR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeNormTransportR12

variable (k : Type) [Field k]
  (G Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  {V D : Type} [Group V] [Group D]
  (I : V →* Aut G) (regularPoints : V →* (base k ⟶ Greg.X))
  (projection : (base k ⟶ Greg.X) →* D) (q : (base k ⟶ G.X) →* D)
  (hq : ∀ u, projection (pointMap k ireg u) = q u)
  (hkernel : projection.ker ≤ (innerHom k Greg).ker)
  (hinner : ∀ v, (I v).hom ≫ ireg =
    ireg ≫ (innerHom k Greg (regularPoints v)).hom)

include hq hkernel hinner in
theorem lift_inner_scheme (v : V) (u : base k ⟶ G.X)
    (hv : projection (regularPoints v) = q u) :
    I v = innerHom k G u := by
  have hproj : projection (regularPoints v) = projection (pointMap k ireg u) :=
    hv.trans (hq u).symm
  have hk : regularPoints v * (pointMap k ireg u)⁻¹ ∈ projection.ker := by
    change projection (regularPoints v * (pointMap k ireg u)⁻¹) = 1
    rw [map_mul, map_inv, hproj, mul_inv_cancel]
  have hs := hkernel hk
  change innerHom k Greg (regularPoints v * (pointMap k ireg u)⁻¹) = 1 at hs
  rw [map_mul, map_inv] at hs
  have he : innerHom k Greg (regularPoints v) = innerHom k Greg (pointMap k ireg u) :=
    mul_inv_eq_one.mp hs
  have hn := inner_natural k ireg u
  have hi : (I v).hom ≫ ireg = (innerHom k G u).hom ≫ ireg := by
    rw [hinner, he]
    exact hn.symm
  apply Aut.ext
  apply Grp.hom_ext
  apply (cancel_mono ireg.hom.hom).mp
  exact congrArg (fun f : G ⟶ Greg => f.hom.hom) hi

include hq hkernel hinner in
theorem actual_positive_field_scheme (phi : End G) (w h : base k ⟶ G.X) (v : V)
    (hv : projection (regularPoints v) =
      q (E6O7OriginalFieldCorrectionR44.correction k G phi w h)) :
    (Aut.toEnd G) (I v) * phi =
      (innerHom k G h).conj (innerEnd k G w⁻¹ * phi) := by
  rw [lift_inner_scheme k G Greg ireg I regularPoints projection q hq hkernel hinner v _ hv]
  exact (E6O7OriginalFieldCorrectionR44.corrected_normal_form k G phi w h).symm

end Feit.E6O7RegularLiftSchemeActionR44
