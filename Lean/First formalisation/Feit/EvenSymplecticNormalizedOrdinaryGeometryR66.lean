import Feit.HomogeneousLangGeometryR8
import Feit.HomogeneousLangTranslationActionR8
import Feit.GroupSchemeConjugatedFixedInclusionR12
import Feit.SchemeConjugateNormalizerR8

/-! Ordinary DL geometry at the SAME normalization witness.
The source application takes the original radical i and its positive F-image j,
then conjugates BOTH by h=(eta u)^(-1).  F is the original Phi^f, not the
selected smaller positive power.  Only structural quotient/orbit/image and
original radical-normalizer clauses are inputs.  No operator, Euler trace,
comparison, pairing or matched result is supplied.

The finite-coordinate action below is on the SAME normalized geometry.  It
does not identify a pre-normalization operator with this quotient: the actual
old-to-normalized quotient isomorphism and cohomological naturality are separate.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenSymplecticNormalizedOrdinaryGeometryR66
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientOrbitR8
open HomogeneousLangFiberR8 GroupSchemeImageNormalizerR8
open GroupSchemeConjugatedFixedInclusionR12 GroupSchemeFixedPointActionR8

variable (k : Type) [Field k] [IsAlgClosed k]
variable {G U J : Grp (Over (Spec (CommRingCat.of k)))}

private theorem conjugated_normalizes (i : U ⟶ G) (h b : base k ⟶ G.X)
    (t : CategoryTheory.Aut U) (hb : Normalizes k (i := i) b t.hom) :
    Normalizes k (i := conjugatedInclusion k i h) (h * b * h⁻¹) t.hom := by
  apply (normalizes_iff_square k (conjugatedInclusion k i h) (h*b*h⁻¹) t).mpr
  have ht := SchemeConjugateNormalizerR8.conjugation_square i (innerHom k G h)
    (innerHom k G b) t ((normalizes_iff_square k i b t).mp hb)
  simpa only [conjugatedInclusion, map_mul, map_inv] using ht

variable {S : Type} [Group S] (eta : S →* (base k ⟶ G.X)) (M : Subgroup S) (u : S)
variable (i : U ⟶ G) (j : J ⟶ G) (F : G ⟶ G)
variable (step : U ⟶ J) (hstep : i ≫ F = step ≫ j)
variable (hEtaF : ∀ n : S, eta n ≫ F.hom.hom = eta n)
variable (s : M → CategoryTheory.Aut U)
variable (hs : ∀ m : M, Normalizes k (i := i) (eta (m : S)) (s m).hom)

include hEtaF in
theorem inner_commutes :
    (innerHom k G ((eta u)⁻¹)).hom ≫ F = F ≫ (innerHom k G ((eta u)⁻¹)).hom := by
  have hu := hEtaF u
  change pointEnd k F (eta u) = eta u at hu
  have hinv : pointEnd k F ((eta u)⁻¹) = (eta u)⁻¹ := by
    rw [map_inv, hu]
  change (eta u)⁻¹ ≫ F.hom.hom = (eta u)⁻¹ at hinv
  simpa only [hinv] using inner_natural k F ((eta u)⁻¹)

include hstep hEtaF in
theorem normalized_step :
    conjugatedInclusion k i ((eta u)⁻¹) ≫ F =
      step ≫ conjugatedInclusion k j ((eta u)⁻¹) := by
  unfold conjugatedInclusion
  rw [Category.assoc, inner_commutes k eta u F hEtaF,
    ← Category.assoc, hstep, Category.assoc]

include hs in
theorem lower_normalizes
    (m : M.map (MulAut.conj u⁻¹).toMonoidHom) :
    Normalizes k (i := conjugatedInclusion k i ((eta u)⁻¹)) (eta (m : S))
      (s (((MulAut.conj u⁻¹).subgroupMap M).symm m)).hom := by
  let eM := (MulAut.conj u⁻¹).subgroupMap M
  have he := congrArg (fun x : M.map (MulAut.conj u⁻¹).toMonoidHom => (x : S))
    (eM.apply_symm_apply m)
  change u⁻¹ * ((eM.symm m : M) : S) * (u⁻¹)⁻¹ = (m : S) at he
  have hp : (eta u)⁻¹ * eta (((eM.symm m : M) : S)) * ((eta u)⁻¹)⁻¹ = eta (m : S) := by
    simpa only [map_mul, map_inv] using congrArg eta he
  have hn := conjugated_normalizes k i ((eta u)⁻¹)
    (eta (((eM.symm m : M) : S))) (s (eM.symm m)) (hs (eM.symm m))
  rw [hp] at hn
  exact hn

variable (hi : IsClosedImmersion (conjugatedInclusion k i ((eta u)⁻¹)).hom.hom.left)
variable (hj : IsClosedImmersion (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left) (hred : IsReduced G.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
variable (Q : QuotientData k G U (conjugatedInclusion k i ((eta u)⁻¹)))
variable (T : QuotientData k G J (conjugatedInclusion k j ((eta u)⁻¹)))
variable (hImage : ((conjugatedInclusion k i ((eta u)⁻¹)) ≫ F).hom.hom.left.ker =
    (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left.ker)

def imageAction : M.map (MulAut.conj u⁻¹).toMonoidHom →* CategoryTheory.Aut J := by
  letI : IsClosedImmersion (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left := hj
  exact GroupSchemeImageNormalizerR8.action k
    (conjugatedInclusion k i ((eta u)⁻¹)) (conjugatedInclusion k j ((eta u)⁻¹)) F hImage
    (eta.comp (M.map (MulAut.conj u⁻¹).toMonoidHom).subtype)
    (fun m => s (((MulAut.conj u⁻¹).subgroupMap M).symm m))
    (lower_normalizes k eta M u i s hs)

include hEtaF in
theorem image_normalizes (m : M.map (MulAut.conj u⁻¹).toMonoidHom) :
    Normalizes k (i := conjugatedInclusion k j ((eta u)⁻¹)) (eta (m : S))
      (imageAction k eta M u i j F s hs hj hImage m).hom := by
  letI : IsClosedImmersion (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left := hj
  have ht := GroupSchemeImageNormalizerR8.normalizes k
    (conjugatedInclusion k i ((eta u)⁻¹)) (conjugatedInclusion k j ((eta u)⁻¹)) F hImage
    (eta.comp (M.map (MulAut.conj u⁻¹).toMonoidHom).subtype)
    (fun m => s (((MulAut.conj u⁻¹).subgroupMap M).symm m))
    (lower_normalizes k eta M u i s hs) m
  change Normalizes k (i := conjugatedInclusion k j ((eta u)⁻¹))
    (eta (m : S) ≫ F.hom.hom) (imageAction k eta M u i j F s hs hj hImage m).hom at ht
  rw [hEtaF (m : S)] at ht
  exact ht

def ordinaryGeometry : ClassicalCompactSupportInterfaceR8.Geometry k :=
  HomogeneousLangGeometryR8.geometry k
    (conjugatedInclusion k i ((eta u)⁻¹)) (conjugatedInclusion k j ((eta u)⁻¹))
    hi hj hft hqc haff hred hQuotient hOrbit Q T F step
    (normalized_step k eta u i j F step hstep hEtaF)

def ordinaryAction : (S × M.map (MulAut.conj u⁻¹).toMonoidHom) →*
    CategoryTheory.Aut (ordinaryGeometry k eta u i j F step hstep hEtaF
      hi hj hft hqc haff hred hQuotient hOrbit Q T).obj :=
  HomogeneousLangTranslationActionR8.action k
    (conjugatedInclusion k i ((eta u)⁻¹)) (conjugatedInclusion k j ((eta u)⁻¹)) Q T
    (intersectionQuotient k (conjugatedInclusion k i ((eta u)⁻¹))
      (conjugatedInclusion k j ((eta u)⁻¹)) hi hj hft hqc haff hQuotient)
    (canonicalOrbit k (conjugatedInclusion k i ((eta u)⁻¹))
      (conjugatedInclusion k j ((eta u)⁻¹)) hi hj hft hqc haff hQuotient Q T)
    (canonicalOrbit_square k (conjugatedInclusion k i ((eta u)⁻¹))
      (conjugatedInclusion k j ((eta u)⁻¹)) hi hj hft hqc haff hQuotient Q T)
    F step (normalized_step k eta u i j F step hstep hEtaF)
    eta (eta.comp (M.map (MulAut.conj u⁻¹).toMonoidHom).subtype)
    (fun m => s (((MulAut.conj u⁻¹).subgroupMap M).symm m))
    (imageAction k eta M u i j F s hs hj hImage)
    (lower_normalizes k eta M u i s hs)
    (image_normalizes k eta M u i j F hEtaF s hs hj hImage)
    hEtaF (fun m => hEtaF (m : S))

theorem ordinaryAction_on_lift (n : S) (m : M.map (MulAut.conj u⁻¹).toMonoidHom)
    (Z : Over (Spec (CommRingCat.of k)))
    (y : Z ⟶ (ordinaryGeometry k eta u i j F step hstep hEtaF
      hi hj hft hqc haff hred hQuotient hOrbit Q T).obj) (g : Z ⟶ G.X)
    (hy : y ≫ toQuotient k Q T F step (normalized_step k eta u i j F step hstep hEtaF)
      (canonicalOrbit k (conjugatedInclusion k i ((eta u)⁻¹))
        (conjugatedInclusion k j ((eta u)⁻¹)) hi hj hft hqc haff hQuotient Q T) = g ≫ Q.quotientMap) :
    (y ≫ (ordinaryAction k eta M u i j F step hstep hEtaF s hs
      hi hj hft hqc haff hred hQuotient hOrbit Q T hImage (n,m)).hom) ≫
        toQuotient k Q T F step (normalized_step k eta u i j F step hstep hEtaF)
          (canonicalOrbit k (conjugatedInclusion k i ((eta u)⁻¹))
            (conjugatedInclusion k j ((eta u)⁻¹)) hi hj hft hqc haff hQuotient Q T) =
      ((baseMap k Z ≫ eta n) * g * (baseMap k Z ≫ eta (m : S))⁻¹) ≫ Q.quotientMap := by
  exact HomogeneousLangTranslationActionR8.action_on_lift k
    (conjugatedInclusion k i ((eta u)⁻¹)) (conjugatedInclusion k j ((eta u)⁻¹)) Q T
    (intersectionQuotient k (conjugatedInclusion k i ((eta u)⁻¹))
      (conjugatedInclusion k j ((eta u)⁻¹)) hi hj hft hqc haff hQuotient)
    (canonicalOrbit k (conjugatedInclusion k i ((eta u)⁻¹))
      (conjugatedInclusion k j ((eta u)⁻¹)) hi hj hft hqc haff hQuotient Q T)
    (canonicalOrbit_square k (conjugatedInclusion k i ((eta u)⁻¹))
      (conjugatedInclusion k j ((eta u)⁻¹)) hi hj hft hqc haff hQuotient Q T)
    F step (normalized_step k eta u i j F step hstep hEtaF)
    eta (eta.comp (M.map (MulAut.conj u⁻¹).toMonoidHom).subtype)
    (fun m => s (((MulAut.conj u⁻¹).subgroupMap M).symm m))
    (imageAction k eta M u i j F s hs hj hImage)
    (lower_normalizes k eta M u i s hs)
    (image_normalizes k eta M u i j F hEtaF s hs hj hImage)
    hEtaF (fun m => hEtaF (m : S)) n m Z y g hy

theorem ordinaryAction_coordinates (n : S) (m : M.map (MulAut.conj u⁻¹).toMonoidHom) :
    let eN := MulAut.conj u⁻¹
    let eM := eN.subgroupMap M
    let act := ordinaryAction k eta M u i j F step hstep hEtaF s hs
      hi hj hft hqc haff hred hQuotient hOrbit Q T hImage
    (act.comp (eN.prodCongr eM).toMonoidHom) (eN.symm n, eM.symm m) = act (n,m) := by
  exact congrArg (ordinaryAction k eta M u i j F step hstep hEtaF s hs
    hi hj hft hqc haff hred hQuotient hOrbit Q T hImage)
    (((MulAut.conj u⁻¹).prodCongr ((MulAut.conj u⁻¹).subgroupMap M)).apply_symm_apply (n,m))

end Feit.EvenSymplecticNormalizedOrdinaryGeometryR66
