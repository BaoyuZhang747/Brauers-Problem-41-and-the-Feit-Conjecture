import Feit.E6O7OriginalSelectedSeriesR44
import Feit.GroupSchemeCorrectionRationalityR12

/-! Original O7 field word. The SAME h and pinned word give the literal
correction u = h n_w^{-1} phi(h)^{-1}. Its adjoint image is rational,
derived from the corrected root/graph relation and the actual quotient
point squares. The simply connected point group is not declared centre
free. No inverse Frobenius, point-density argument, arbitrary new inner
correction or rationality premise for u is used. The source still supplies
the precise adjoint quotient and Frobenius-surjectivity interpretation.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalFieldCorrectionR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8

variable (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))

def correction (phi : End G) (w h : base k ⟶ G.X) : base k ⟶ G.X :=
  h * w⁻¹ * (pointEnd k phi h)⁻¹

theorem corrected_normal_form (phi : End G) (w h : base k ⟶ G.X) :
    (innerHom k G h).conj (innerEnd k G w⁻¹ * phi) =
      innerEnd k G (correction k G phi w h) * phi := by
  have hc : (innerHom k G h).conj (innerEnd k G w⁻¹ * phi) =
      innerEnd k G h * (innerEnd k G w⁻¹ * phi) * innerEnd k G h⁻¹ := by
    rw [Iso.conj_apply]
    change (innerHom k G h).inv ≫ (innerEnd k G w⁻¹ * phi) ≫ (innerHom k G h).hom =
      (innerHom k G h⁻¹).hom ≫ ((innerEnd k G w⁻¹ * phi) ≫ (innerHom k G h).hom)
    simp only [map_inv, Aut.Aut_inv_def, Iso.symm_hom]
  rw [hc]
  calc
    _ = (innerEnd k G h * innerEnd k G w⁻¹) *
        (phi * innerEnd k G h⁻¹) := by simp only [mul_assoc]
    _ = (innerEnd k G h * innerEnd k G w⁻¹) *
        (innerEnd k G (pointEnd k phi h⁻¹) * phi) := by rw [innerEnd_natural k G phi h⁻¹]
    _ = innerEnd k G (correction k G phi w h) * phi := by
      simp only [correction, map_inv, map_mul, mul_assoc]

theorem corrected_commutes_full (phi : End G) (gamma : Aut G)
    (w h : base k ⟶ G.X) (m : ℕ)
    (hroot : ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi))^m = phi^m)
    (hgraph : Commute ((Aut.toEnd G) gamma)
      ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi))) :
    Commute ((Aut.toEnd G) gamma * phi^m)
      ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi)) := by
  apply hgraph.mul_left
  rw [← hroot]
  exact Commute.pow_self _ m

theorem adjoint_correction_fixed (phi : End G) (gamma : Aut G)
    (w h : base k ⟶ G.X) (m : ℕ)
    (hroot : ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi))^m = phi^m)
    (hgraph : Commute ((Aut.toEnd G) gamma)
      ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi)))
    (hphi : Commute ((Aut.toEnd G) gamma) phi)
    {D : Type} [Group D] (q : (base k ⟶ G.X) →* D)
    (hq : Function.Surjective q) (Fd phid : D →* D)
    (hqF : ∀ x, q (pointEnd k ((Aut.toEnd G) gamma * phi^m) x) = Fd (q x))
    (hqphi : ∀ x, q (pointEnd k phi x) = phid (q x))
    (hcenter : Subgroup.center D = ⊥)
    (hsurj : Function.Surjective (Fd.comp phid)) :
    Fd (q (correction k G phi w h)) = q (correction k G phi w h) := by
  let F := (Aut.toEnd G) gamma * phi^m
  let F0 := (innerHom k G h).conj (innerEnd k G w⁻¹ * phi)
  let u := correction k G phi w h
  have hFphi : Commute F phi := hphi.mul_left (Commute.pow_self phi m)
  have hFF0 : Commute F F0 := corrected_commutes_full k G phi gamma w h m hroot hgraph
  have hnormal : ∀ x, q (pointEnd k F0 x) = q u * phid (q x) * (q u)⁻¹ := by
    intro x
    change q (pointEnd k ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi)) x) = _
    rw [corrected_normal_form, GroupSchemeCorrectionRationalityR12.inner_corrected_apply,
      map_mul, map_mul, map_inv, hqphi]
  apply CenterFreeEndomorphismRationalityR12.fixed_of_corrected_commute
    Fd phid (q u) hcenter hsurj
  · intro x
    obtain ⟨y, rfl⟩ := hq x
    calc
      Fd (phid (q y)) = Fd (q (pointEnd k phi y)) := congrArg Fd (hqphi y).symm
      _ = q (pointEnd k F (pointEnd k phi y)) := (hqF _).symm
      _ = q (pointEnd k phi (pointEnd k F y)) := congrArg q
        (GroupSchemeCorrectionRationalityR12.point_commute k G F phi hFphi y)
      _ = phid (q (pointEnd k F y)) := hqphi _
      _ = phid (Fd (q y)) := congrArg phid (hqF y)
  · intro x
    obtain ⟨y, rfl⟩ := hq x
    calc
      Fd (q u * phid (q y) * (q u)⁻¹) = Fd (q (pointEnd k F0 y)) :=
        congrArg Fd (hnormal y).symm
      _ = q (pointEnd k F (pointEnd k F0 y)) := (hqF _).symm
      _ = q (pointEnd k F0 (pointEnd k F y)) := congrArg q
        (GroupSchemeCorrectionRationalityR12.point_commute k G F F0 hFF0 y)
      _ = q u * phid (q (pointEnd k F y)) * (q u)⁻¹ := hnormal _
      _ = q u * phid (Fd (q y)) * (q u)⁻¹ := by rw [hqF]

end Feit.E6O7OriginalFieldCorrectionR44
