import Feit.E6O7OriginalLowerActionR45

/-! Identify the constructed lower action with the SAME chosen Levi
isogeny used in the rational-series source. Closed-image factorization is
unique by monicity; the restriction need not be a scheme automorphism.
This is the native bridge from a supplied pretransport isogeny square to
the actual lower fixed-group operator appearing in the whole-series pair.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalLowerOperatorR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open E6O7AlgebraicSeriesPairR45 E6O7OriginalLowerActionR45

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {A X : Type} [Group A] [MulAction A X]
  (D : LeviImages k G (X := X)) (x : X)
  (representative : A → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  [Mono (D.inclusion x).hom.hom]

theorem restriction_eq (a : MulAction.stabilizer A x) (psi : End (D.group x))
    (hsquare : psi ≫ D.inclusion x = D.inclusion x ≫ representative a.val) :
    restriction k G D x representative himage a = psi := by
  apply Grp.hom_ext
  apply (cancel_mono (D.inclusion x).hom.hom).mp
  exact congrArg (fun f : D.group x ⟶ G => f.hom.hom)
    ((restriction_square k G D x representative himage a).trans hsquare.symm)

variable (F : End G) (FL : End (D.group x))
  (hFL : FL ≫ D.inclusion x = D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F = F ≫ representative a)
  (upperAction : A →* MulAut (fixedPoints k F))
  (hupper : ∀ a n, (upperAction a n).val = pointEnd k (representative a) n.val)

theorem same_lower_operator (a : MulAction.stabilizer A x) (psi : End (D.group x))
    (hsquare : psi ≫ D.inclusion x = D.inclusion x ≫ representative a.val)
    (m : fixedPoints k FL) :
    (lowerAction k G D x representative himage F FL hFL hcomm upperAction hupper a m).val =
      pointEnd k psi m.val := by
  rw [lowerAction_point, restriction_eq k G D x representative himage a psi hsquare]

end Feit.E6O7OriginalLowerOperatorR45
