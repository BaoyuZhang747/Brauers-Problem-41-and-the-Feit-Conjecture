import Feit.FiniteModelFixedActionR12

/-! The SAME rational inner conjugator acts on the original fixed-point group.
The full geometric generator, its return power and finite-model Domain are
transported explicitly. No finite conjugacy or target recognition is assumed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReeOriginalRationalInnerFixedActionR63
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeImageNormalizerR8 GroupSchemeInnerEndR12
open GroupSchemePointEndPowerR11 FiniteModelFixedActionR12

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))

/-- Rationality of the SAME a fixes F under its actual scheme conjugation. -/
theorem inner_conj_fixed (F : End G) (a : base k ⟶ G.X)
    (hf : pointEnd k F a = a) : (innerHom k G a).conj F = F := by
  have hn := inner_natural k F a
  change (innerHom k G a).hom ≫ F =
    F ≫ (innerHom k G (pointEnd k F a)).hom at hn
  rw [hf] at hn
  change (innerHom k G a).inv ≫ F ≫ (innerHom k G a).hom = F
  rw [← hn, ← Category.assoc,
    (innerHom k G a).inv_hom_id, Category.id_comp]

/-- Conjugation by the rational a preserves the full original return power. -/
theorem inner_conj_return (gamma F : End G) (r : ℕ)
    (hReturn : gamma ^ r = F) (a : base k ⟶ G.X)
    (hf : pointEnd k F a = a) : ((innerHom k G a).conj gamma) ^ r = F :=
  ((innerHom k G a).conj_pow gamma r).symm.trans
    ((congrArg (innerHom k G a).conj hReturn).trans (inner_conj_fixed k G F a hf))

private theorem point_inner_conj (gamma : End G) (a x : base k ⟶ G.X) :
    pointEnd k ((innerHom k G a).conj gamma) x =
      a * pointEnd k gamma (a⁻¹ * x * a) * a⁻¹ := by
  have hinv : (innerHom k G a).inv = innerEnd k G (a⁻¹) :=
    (congrArg (fun v : Aut G => v.hom) (map_inv (innerHom k G) a)).symm
  have hc : (innerHom k G a).conj gamma =
      innerEnd k G a * gamma * innerEnd k G (a⁻¹) := by
    change (innerHom k G a).inv ≫ gamma ≫ (innerHom k G a).hom =
      innerEnd k G a * gamma * innerEnd k G (a⁻¹)
    exact congrArg (fun q : End G => q ≫ gamma ≫ (innerHom k G a).hom) hinv
  have hm := congrArg (pointEndHom k) hc
  rw [map_mul, map_mul] at hm
  have hx := congrArg (fun f : Monoid.End (base k ⟶ G.X) => f x) hm
  change pointEnd k ((innerHom k G a).conj gamma) x =
    pointEnd k (innerEnd k G a)
      (pointEnd k gamma (pointEnd k (innerEnd k G (a⁻¹)) x)) at hx
  simpa only [innerEnd_point, inv_inv] using hx

/-- The transported full fixed action is conjugated by the SAME rational a.
Both the new commutation proof and finite-model certificate are constructed. -/
theorem original_fixedAut
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (gamma F : End G) (r : ℕ) (hReturn : gamma ^ r = F)
    (hDomain : FiniteModelSteinbergR11.Domain K k G gamma)
    (a : base k ⟶ G.X) (hf : pointEnd k F a = a) :
    fixedAut k G K ((innerHom k G a).conj gamma) F
      (commute_of_power k G ((innerHom k G a).conj gamma) F r
        (inner_conj_return k G gamma F r hReturn a hf))
      (FiniteModelSteinbergConjugateR11.domain_conjugate K k G gamma hDomain
        (innerHom k G a)) =
    MulAut.congr (rationalInner k G F a hf)
      (fixedAut k G K gamma F (commute_of_power k G gamma F r hReturn) hDomain) := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  change pointEnd k ((innerHom k G a).conj gamma) x.val =
    a * pointEnd k gamma (a⁻¹ * x.val * a) * a⁻¹
  exact point_inner_conj k G gamma a x.val

end Feit.ReeOriginalRationalInnerFixedActionR63
