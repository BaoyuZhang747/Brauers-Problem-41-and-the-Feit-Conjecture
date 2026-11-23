import Feit.EvenDTrialityVaryingImagesR55

/-! The actual positive-image transitions preserve the original image
factorizations. Their coordinate pullbacks are injective because the SAME
next-image factorization already has injective coordinates. This supplies
the component input needed by the retained finite-product image argument;
no new image choice, inverse Frobenius, product parabolic or BDR comparison
is supplied or constructed here. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalImageTransitionsR58
open EvenDTrialityVaryingImagesR55

variable {k : Type} [Field k]

/-- The next step is the composite through the SAME preceding image. -/
theorem step_transition (D : Data k) (n : ℕ) :
    (image D n).step ≫ transition D n = (image D (n+1)).step := by
  letI := (image D (n+1)).closed
  letI := GroupSchemeImageAutomorphismR8.inclusion_mono k (image D (n+1)).j
  apply (cancel_mono (image D (n+1)).j).mp
  calc
    ((image D n).step ≫ transition D n) ≫ (image D (n+1)).j =
        (image D n).step ≫ ((image D n).j ≫ D.psi) := by
      rw [Category.assoc, ← transition_square D n]
    _ = (D.i ≫ D.psi^n) ≫ D.psi := by
      rw [← Category.assoc, ← (image D n).factorization]
    _ = D.i ≫ D.psi^(n+1) := by
      simp only [pow_succ', End.mul_def, Category.assoc]
    _ = (image D (n+1)).step ≫ (image D (n+1)).j :=
      (image D (n+1)).factorization

/-- Injective coordinates of the next original image force injectivity of
the actual transition's coordinate map, without pointwise surjectivity. -/
theorem transition_coordinate_injective (D : Data k) (n : ℕ) :
    Function.Injective (transition D n).hom.hom.left.appTop := by
  have he := congrArg
    (fun f : D.U ⟶ (image D (n+1)).J => f.hom.hom.left.appTop)
    (step_transition D n)
  intro x y hxy
  apply (image D (n+1)).coordinate_injective
  rw [← he]
  change (image D n).step.hom.hom.left.appTop
      ((transition D n).hom.hom.left.appTop x) =
    (image D n).step.hom.hom.left.appTop
      ((transition D n).hom.hom.left.appTop y)
  exact congrArg (image D n).step.hom.hom.left.appTop hxy

end Feit.EvenDOriginalImageTransitionsR58
