import Feit.E6O7OriginalRegularLiftR44
import Feit.RegularSemilinearExtensionR8
import Feit.UniversalProductCover

/-! Identify the field word on the ORIGINAL perfect normal group.
The lift v is the fixed regular lift of the SAME adjoint correction u.
The actual quotient/action squares and the native scheme normal form show
that (v,e) agrees with F0 after the central quotient. Retained uniqueness
of homomorphisms from a perfect group through a central kernel gives
equality on N itself, without discarding the centre or assuming the final
action identity. Actual algebraic Levi/series pair membership is separate.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalFieldWordR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open LangFixedTransporterR3 RegularSemilinearExtensionR8

theorem actual_field_word
    (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    (phi : End G) (w h : base k ⟶ G.X)
    {N V D E : Type} [Group N] [Group V] [Group D] [Group E] [Group.IsPerfect N]
    (q : (base k ⟶ G.X) →* D) (phid : D →* D)
    (hqphi : ∀ x, q (pointEnd k phi x) = phid (q x))
    (iN : N →* (base k ⟶ G.X))
    (hcentral : (q.comp iN).ker ≤ Subgroup.center N)
    (Freg : MulAut V) (projection : V →* D)
    (j : N →* fixedSubgroup Freg)
    (c : fixedSubgroup Freg →* MulAut N)
    (rho : E →* MulAut (fixedSubgroup Freg)) (b : E →* MulAut N)
    (hj : Function.Injective j)
    (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
    (hb : ∀ e n, j (b e n) = rho e (j n))
    (hregular : ∀ v n, q (iN (c v n)) =
      projection v.val * q (iN n) * (projection v.val)⁻¹)
    (e : E) (hfield : ∀ n, q (iN (b e n)) = phid (q (iN n)))
    (a0 : MulAut N)
    (ha0 : ∀ n, iN (a0 n) =
      pointEnd k ((innerHom k G h).conj (innerEnd k G w⁻¹ * phi)) (iN n))
    (v : fixedSubgroup Freg)
    (hv : projection v.val = q (E6O7OriginalFieldCorrectionR44.correction k G phi w h)) :
    (⟨v,e⟩ : Extension rho).right = e ∧
      action j c rho b hj hc hb (⟨v,e⟩ : Extension rho) = a0 := by
  refine ⟨rfl, ?_⟩
  have hquot : (q.comp iN).comp
      (action j c rho b hj hc hb (⟨v,e⟩ : Extension rho)).toMonoidHom =
      (q.comp iN).comp a0.toMonoidHom := by
    apply MonoidHom.ext
    intro n
    change q (iN (c v (b e n))) = q (iN (a0 n))
    rw [hregular, hfield, hv, ha0,
      E6O7OriginalFieldCorrectionR44.corrected_normal_form,
      GroupSchemeCorrectionRationalityR12.inner_corrected_apply,
      map_mul, map_mul, map_inv, hqphi]
  have he := perfect_lift_unique (q.comp iN) hcentral
    (action j c rho b hj hc hb (⟨v,e⟩ : Extension rho)).toMonoidHom a0.toMonoidHom hquot
  apply MulEquiv.ext
  intro n
  exact congrArg (fun f : N →* N => f n) he

end Feit.E6O7OriginalFieldWordR44
