import Feit.E6O7OriginalSelectedSeriesR44
import Feit.FiniteModelFixedInclusionR12
import Feit.VirtualCentralizerTheorem

/-! The SAME O7 Lang witness embeds the chosen Levi's fixed group into
the original normal group. Its image is the literal fixedMap for the
transported inclusion iL followed by Int(h), not an arbitrary isomorphic
lower group. The original lower character is pulled through this derived
range equivalence and retains its exact value field. The selected Levi's
root/graph squares remain source inputs; h is not assumed F-fixed.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalLowerGroupR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeNormTransportR12
open FiniteModelFixedInclusionR12 E6O7SameWitnessLeviTransportR44 VirtualFiberProduct

variable (k : Type) [Field k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))}
  (iL : L ⟶ G) (psi : End G) (psiL : End L)
  (gamma : Aut G) (gammaL : Aut L)
  (hL : iL ≫ psi = psiL ≫ iL)
  (hgL : iL ≫ gamma.hom = gammaL.hom ≫ iL)

include hL in
theorem power_square (m : ℕ) : iL ≫ psi^m = (psiL^m) ≫ iL := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    change iL ≫ (psi ≫ psi^m) = (psiL ≫ psiL^m) ≫ iL
    rw [← Category.assoc, hL, Category.assoc, ih, ← Category.assoc]

include hL hgL in
theorem twisted_square (m : ℕ) :
    iL ≫ ((Aut.toEnd G) gamma * psi^m) =
      ((Aut.toEnd L) gammaL * psiL^m) ≫ iL := by
  change iL ≫ ((psi^m) ≫ gamma.hom) = ((psiL^m) ≫ gammaL.hom) ≫ iL
  rw [← Category.assoc, power_square k iL psi psiL hL,
    Category.assoc, hgL, ← Category.assoc]

variable (F : End G) (h : base k ⟶ G.X)
  (hh : pointAut k gamma h = h) (m : ℕ)
  (hroot : ((innerHom k G h).conj psi)^m = F)

include hL hgL hh hroot in
theorem transported_square :
    ((Aut.toEnd L) gammaL * psiL^m) ≫ (iL ≫ (innerHom k G h).hom) =
      (iL ≫ (innerHom k G h).hom) ≫ ((Aut.toEnd G) gamma * F) := by
  rw [← Category.assoc, ← twisted_square k iL psi psiL gamma gammaL hL hgL,
    Category.assoc, ← original_twisted_intertwines k psi F gamma h hh m hroot,
    ← Category.assoc]

def originalLowerMap :
    fixedPoints k ((Aut.toEnd L) gammaL * psiL^m) →*
      fixedPoints k ((Aut.toEnd G) gamma * F) :=
  fixedMap k (iL ≫ (innerHom k G h).hom)
    ((Aut.toEnd L) gammaL * psiL^m) ((Aut.toEnd G) gamma * F)
    (transported_square k iL psi psiL gamma gammaL hL hgL F h hh m hroot)

theorem originalLowerMap_value
    (x : fixedPoints k ((Aut.toEnd L) gammaL * psiL^m)) :
    (originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot x).val =
      h * pointMap k iL x.val * h⁻¹ := by
  change x.val ≫ (iL.hom.hom ≫ (innerHom k G h).hom.hom.hom) = _
  rw [← Category.assoc]
  exact innerEnd_point k G h (pointMap k iL x.val)

theorem originalLowerMap_eq :
    originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot =
      (twistedFixedEquiv k psi F gamma h hh m hroot).toMonoidHom.comp
        (fixedMap k iL ((Aut.toEnd L) gammaL * psiL^m)
          ((Aut.toEnd G) gamma * psi^m)
          (twisted_square k iL psi psiL gamma gammaL hL hgL m).symm) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  change x.val ≫ (iL.hom.hom ≫ (innerHom k G h).hom.hom.hom) =
    (x.val ≫ iL.hom.hom) ≫ (innerHom k G h).hom.hom.hom
  exact (Category.assoc _ _ _).symm

theorem originalLowerMap_injective [Mono iL.hom.hom] :
    Function.Injective
      (originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot) := by
  rw [originalLowerMap_eq]
  exact (twistedFixedEquiv k psi F gamma h hh m hroot).injective.comp
    (fixedMap_injective k iL _ _ _)

def originalLowerEquiv [Mono iL.hom.hom] :
    fixedPoints k ((Aut.toEnd L) gammaL * psiL^m) ≃*
      (originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot).range :=
  MulEquiv.ofBijective
    (originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr
      (originalLowerMap_injective k iL psi psiL gamma gammaL hL hgL F h hh m hroot),
      (originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot).rangeRestrict_surjective⟩

theorem originalLowerEquiv_value [Mono iL.hom.hom]
    (x : fixedPoints k ((Aut.toEnd L) gammaL * psiL^m)) :
    (originalLowerEquiv k iL psi psiL gamma gammaL hL hgL F h hh m hroot x).val.val =
      h * pointMap k iL x.val * h⁻¹ :=
  originalLowerMap_value k iL psi psiL gamma gammaL hL hgL F h hh m hroot x

def originalCharacter [Mono iL.hom.hom]
    (theta : Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m))) :
    Irr (originalLowerMap k iL psi psiL gamma gammaL hL hgL F h hh m hroot).range :=
  pullbackIrr (originalLowerEquiv k iL psi psiL gamma gammaL hL hgL F h hh m hroot).symm theta

theorem originalCharacter_back [Mono iL.hom.hom]
    (theta : Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m))) :
    pullbackIrr (originalLowerEquiv k iL psi psiL gamma gammaL hL hgL F h hh m hroot)
      (originalCharacter k iL psi psiL gamma gammaL hL hgL F h hh m hroot theta) = theta := by
  apply Irr.ext
  intro x
  simp only [originalCharacter, pullbackIrr_apply, MulEquiv.symm_apply_apply]

theorem originalCharacter_field [Mono iL.hom.hom]
    (theta : Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m))) :
    (originalCharacter k iL psi psiL gamma gammaL hL hgL F h hh m hroot theta).field =
      theta.field :=
  VirtualCentralizer.pullbackIrr_field _ theta

end Feit.E6O7OriginalLowerGroupR44
