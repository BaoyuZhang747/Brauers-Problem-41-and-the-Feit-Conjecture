import Feit.EvenDTrialityLangIncidenceR56
import Feit.ImportedAlgebraicGeometryPullbackCarrierR6

/-! Two actual base changes provide representatives for every point of the
same initial Lang pullback. The resulting cover is proved surjective and
locally of finite type using retained APIs. Flatness after base change,
finite presentation, fppf descent and reduced DL/cohomology recognition
are not asserted here. No global representative is assumed or chosen. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityLangLocalLiftsR56
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private def baseChange {B : Scheme} {X Y T : Over B} (f : X ⟶ Y) (x : T ⟶ Y) :
    Over B := Over.mk (pullback.snd f.left x.left ≫ T.hom)

private def coverMap {B : Scheme} {X Y T : Over B} (f : X ⟶ Y) (x : T ⟶ Y) :
    baseChange f x ⟶ T := Over.homMk (pullback.snd f.left x.left) rfl

private def representative {B : Scheme} {X Y T : Over B} (f : X ⟶ Y) (x : T ⟶ Y) :
    baseChange f x ⟶ X :=
  Over.homMk (pullback.fst f.left x.left) (by
    change pullback.fst f.left x.left ≫ X.hom =
      pullback.snd f.left x.left ≫ T.hom
    rw [← f.w, ← Category.assoc, pullback.condition, Category.assoc, x.w])

private theorem representative_square {B : Scheme} {X Y T : Over B}
    (f : X ⟶ Y) (x : T ⟶ Y) :
    representative f x ≫ f = coverMap f x ≫ x := by
  apply Over.OverMorphism.ext
  exact pullback.condition

private theorem cover_surjective {B : Scheme} {X Y T : Over B}
    (f : X ⟶ Y) (x : T ⟶ Y) (hf : Surjective f.left) :
    Surjective (coverMap f x).left := by
  letI := hf
  change Surjective (pullback.snd f.left x.left)
  infer_instance

private theorem cover_finiteType {B : Scheme} {X Y T : Over B}
    (f : X ⟶ Y) (x : T ⟶ Y) (hf : LocallyOfFiniteType f.left) :
    LocallyOfFiniteType (coverMap f x).left := by
  letI := hf
  change LocallyOfFiniteType (pullback.snd f.left x.left)
  infer_instance

variable (k : Type) [Field k]
  {G U J : Grp (Over (Spec (CommRingCat.of k)))}
  (i : U ⟶ G) (j : J ⟶ G)
  (Q : QuotientData k G U i) (R : QuotientData k G J j)
  (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))
  (F : G ⟶ G) (s : U ⟶ J) (hs : i ≫ F = s ≫ j)

/-- Both representatives are constructed by base change of the existing
quotient maps. The original point, both projections and factor order stay
fixed. This supplies local representatives, not global ones or fppf descent. -/
theorem locally_lifted_locus (hG : LocallyOfFiniteType G.X.hom)
    (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R F s hs
      (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)) :
    ∃ T' : Over (Spec (CommRingCat.of k)), ∃ e : T' ⟶ T,
    ∃ g h : T' ⟶ G.X, ∃ u : T' ⟶ U.X, ∃ v : T' ⟶ J.X,
      Surjective e.left ∧ LocallyOfFiniteType e.left ∧
      (e ≫ y) ≫ toQuotient k Q R F s hs
        (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) = g ≫ Q.quotientMap ∧
      (e ≫ y) ≫ toOrbit k Q R F s hs
        (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) = h ≫ P.quotientMap ∧
      g⁻¹ * (g ≫ F.hom.hom) = (u ≫ i.hom.hom) * (v ≫ j.hom.hom) := by
  have hQ : LocallyOfFiniteType Q.quotientMap.left := by
    letI : LocallyOfFiniteType (Q.quotientMap.left ≫ Q.quotient.hom) := by
      rw [Q.quotientMap.w]
      exact hG
    exact locallyOfFiniteType_of_comp Q.quotientMap.left Q.quotient.hom
  have hP : LocallyOfFiniteType P.quotientMap.left := by
    letI : LocallyOfFiniteType (P.quotientMap.left ≫ P.quotient.hom) := by
      rw [P.quotientMap.w]
      exact hG
    exact locallyOfFiniteType_of_comp P.quotientMap.left P.quotient.hom
  let q := toQuotient k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)
  let o := toOrbit k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)
  let T1 := baseChange Q.quotientMap (y ≫ q)
  let e1 : T1 ⟶ T := coverMap Q.quotientMap (y ≫ q)
  let g1 : T1 ⟶ G.X := representative Q.quotientMap (y ≫ q)
  let T2 := baseChange P.quotientMap ((e1 ≫ y) ≫ o)
  let e2 : T2 ⟶ T1 := coverMap P.quotientMap ((e1 ≫ y) ≫ o)
  let h : T2 ⟶ G.X := representative P.quotientMap ((e1 ≫ y) ≫ o)
  let e : T2 ⟶ T := e2 ≫ e1
  let g : T2 ⟶ G.X := e2 ≫ g1
  have hq : (e ≫ y) ≫ q = g ≫ Q.quotientMap := by
    change ((e2 ≫ e1) ≫ y) ≫ q = (e2 ≫ g1) ≫ Q.quotientMap
    simp only [Category.assoc]
    exact congrArg (fun z => e2 ≫ z)
      (representative_square Q.quotientMap (y ≫ q)).symm
  have hp : (e ≫ y) ≫ o = h ≫ P.quotientMap := by
    change ((e2 ≫ e1) ≫ y) ≫ o = h ≫ P.quotientMap
    simpa only [Category.assoc] using
      (representative_square P.quotientMap ((e1 ≫ y) ≫ o)).symm
  obtain ⟨u,v,hf⟩ := (EvenDTrialityLangIncidenceR56.lifted_locus_iff
    k i j Q R P F s hs T2 g).mp ⟨e ≫ y,h,hq,hp⟩
  letI : Surjective e1.left := cover_surjective _ _ Q.quotientMap_surjective
  letI : Surjective e2.left := cover_surjective _ _ P.quotientMap_surjective
  letI : LocallyOfFiniteType e1.left := cover_finiteType _ _ hQ
  letI : LocallyOfFiniteType e2.left := cover_finiteType _ _ hP
  refine ⟨T2,e,g,h,u,v,?_,?_,hq,hp,hf⟩
  · change Surjective (e2.left ≫ e1.left)
    infer_instance
  · change LocallyOfFiniteType (e2.left ≫ e1.left)
    infer_instance

open EvenDTrialityVaryingImagesR55 EvenDTrialityVaryingQuotientsR55
open HomogeneousQuotientSkewOrbitR8 HomogeneousQuotientSkewOrbitCoordinatesR8

/-- Original application, using the same chosen quotient/intersection orbit
and terminal image F(U), with no supplied lift of the original point. -/
theorem initial_locally_lifted_locus (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    let Q := quotientQ D r hQuotient 0
    let R := quotientR0 D r hQuotient
    let P := factorQuotient k r D.G
      (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient 0
    let O := initialOrbit k r D.G
      (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) R
    ∀ (T : Over (Spec (CommRingCat.of k)))
      (y : T ⟶ locus k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O),
    ∃ T' : Over (Spec (CommRingCat.of k)), ∃ e : T' ⟶ T,
    ∃ g h : T' ⟶ D.G.X, ∃ u : T' ⟶ D.U.X, ∃ v : T' ⟶ (image D (r+1)).J.X,
      Surjective e.left ∧ LocallyOfFiniteType e.left ∧
      (e ≫ y) ≫ toQuotient k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O = g ≫ Q.quotientMap ∧
      (e ≫ y) ≫ toOrbit k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O = h ≫ P.quotientMap ∧
      g⁻¹ * (g ≫ F.hom.hom) =
        (u ≫ D.i.hom.hom) * (v ≫ (image D (r+1)).j.hom.hom) := by
  intro Q R P O T y
  exact locally_lifted_locus k (image D 0).j (image D (r+1)).j
    Q R P F (image D (r+1)).step (target_square D (r+1) F hpower)
    D.hft T y

end Feit.EvenDTrialityLangLocalLiftsR56
