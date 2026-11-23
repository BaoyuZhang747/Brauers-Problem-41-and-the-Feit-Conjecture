import Feit.E6O7OriginalFieldWordR44

/-! Positive representatives for the ORIGINAL regular semidirect actor.
The representative of (v,e) is literally I(v) followed after the chosen
positive representative of e. No homomorphism E -> End G is asserted:
finite field order only holds on the original fixed group. Actual regular
and field point dictionaries derive the upper action dictionary needed by
the algebraic Levi restriction, and their F squares derive commutation.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7SemilinearRepresentativesR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open RegularSemilinearExtensionR8

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {V E : Type} [Group V] [Group E] (rho : E →* MulAut V)
  (I : V →* Aut G) (positive : E → End G)

def representative (a : Extension rho) : End G :=
  (Aut.toEnd G) (I a.left) * positive a.right

theorem field_word (v : V) (e : E) (phi : End G) (he : positive e = phi) :
    representative k G rho I positive (⟨v,e⟩ : Extension rho) =
      (Aut.toEnd G) (I v) * phi := by
  change (Aut.toEnd G) (I v) * positive e = _
  rw [he]

theorem graph_word (e : E) (gamma : Aut G) (he : positive e = gamma.hom) :
    representative k G rho I positive (SemidirectProduct.inr e) = gamma.hom := by
  change (Aut.toEnd G) (I 1) * positive e = _
  rw [map_one, map_one, one_mul, he]

variable (F : End G)
  (hIF : ∀ v, (I v).hom ≫ F = F ≫ (I v).hom)
  (hpositiveF : ∀ e, positive e ≫ F = F ≫ positive e)

include hIF hpositiveF in
theorem representative_commutes (a : Extension rho) :
    representative k G rho I positive a ≫ F = F ≫ representative k G rho I positive a := by
  change (positive a.right ≫ (I a.left).hom) ≫ F =
    F ≫ (positive a.right ≫ (I a.left).hom)
  rw [Category.assoc, hIF, ← Category.assoc, hpositiveF, Category.assoc]

variable (j : fixedPoints k F →* V)
  (c : V →* MulAut (fixedPoints k F)) (b : E →* MulAut (fixedPoints k F))
  (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))
  (hregularPoint : ∀ v n, (c v n).val = pointAut k (I v) n.val)
  (hpositivePoint : ∀ e n, (b e n).val = pointEnd k (positive e) n.val)

include hregularPoint hpositivePoint in
theorem original_upper_point (a : Extension rho) (n : fixedPoints k F) :
    (action j c rho b hj hc hb a n).val =
      pointEnd k (representative k G rho I positive a) n.val := by
  change (c a.left (b a.right n)).val = _
  rw [hregularPoint, hpositivePoint]
  change (n.val ≫ (positive a.right).hom.hom) ≫ (I a.left).hom.hom.hom =
    n.val ≫ ((positive a.right).hom.hom ≫ (I a.left).hom.hom.hom)
  exact Category.assoc _ _ _

end Feit.E6O7SemilinearRepresentativesR45
