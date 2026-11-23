import Feit.EvenDTrialityLangFppfLiftsR56
import Feit.EvenDTrialityLangUniquenessR56
import Feit.AlgebraicFppfSchemeDescentStatementR56

/-! The SAME initial Lang locus represents the local factorization condition
on the actual test scheme. A point is descended only after its two pullbacks
are proved equal through the existing mono quotient projection. No arbitrary
global representative, reduced-DL identification or cohomology comparison is
assumed or concluded. The precise universal descent clause requires its own
explicit source registration before this application is admitted. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityLangFppfRecognitionR56
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private theorem mono_from_preimmersion {X Y : Scheme.{0}} (f : X ⟶ Y)
    (hf : IsPreimmersion f) : Mono f := by
  letI := hf
  infer_instance

private theorem cover_cancel
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    {X Y Z : Scheme.{0}} (e : X ⟶ Y) (he : AlgebraicFppfBackgroundR56.Fppf e)
    (a b : Y ⟶ Z) (hab : e ≫ a = e ≫ b) : a = b := by
  have hc : pullback.fst e e ≫ (e ≫ a) = pullback.snd e e ≫ (e ≫ a) := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨h,hh,hu⟩ := hDescent e he (e ≫ a) hc
  exact (hu a rfl).trans (hu b hab.symm).symm

private theorem descend_over
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    {B : Scheme.{0}} {X Y Z : Over B} (e : X ⟶ Y)
    (he : AlgebraicFppfBackgroundR56.Fppf e.left) (g : X ⟶ Z)
    (hc : pullback.fst e.left e.left ≫ g.left =
      pullback.snd e.left e.left ≫ g.left) :
    ∃ h : Y ⟶ Z, e ≫ h = g := by
  obtain ⟨h,hh,hu⟩ := hDescent e.left he g.left hc
  have hw : h ≫ Z.hom = Y.hom := by
    apply cover_cancel hDescent e.left he
    calc
      e.left ≫ (h ≫ Z.hom) = (e.left ≫ h) ≫ Z.hom := (Category.assoc _ _ _).symm
      _ = g.left ≫ Z.hom := congrArg (fun f => f ≫ Z.hom) hh
      _ = X.hom := g.w
      _ = e.left ≫ Y.hom := e.w.symm
  refine ⟨Over.homMk h hw, ?_⟩
  apply Over.OverMorphism.ext
  exact hh

private theorem descend_point
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    {B : Scheme.{0}} {X Y L Q : Over B} (q : L ⟶ Q) [Mono q.left]
    (e : X ⟶ Y) (he : AlgebraicFppfBackgroundR56.Fppf e.left)
    (x : Y ⟶ Q) (localPoint : X ⟶ L)
    (hsquare : e ≫ x = localPoint ≫ q) :
    ∃! y : Y ⟶ L, y ≫ q = x := by
  have hs : e.left ≫ x.left = localPoint.left ≫ q.left :=
    congrArg (fun f : X ⟶ Q => f.left) hsquare
  have hc : pullback.fst e.left e.left ≫ localPoint.left =
      pullback.snd e.left e.left ≫ localPoint.left := by
    apply (cancel_mono q.left).mp
    calc
      (pullback.fst e.left e.left ≫ localPoint.left) ≫ q.left =
          pullback.fst e.left e.left ≫ (e.left ≫ x.left) := by
        rw [Category.assoc, ← hs]
      _ = pullback.snd e.left e.left ≫ (e.left ≫ x.left) := by
        rw [← Category.assoc, pullback.condition, Category.assoc]
      _ = (pullback.snd e.left e.left ≫ localPoint.left) ≫ q.left := by
        rw [hs, Category.assoc]
  obtain ⟨y,hy⟩ := descend_over hDescent e he localPoint hc
  have hxy : y ≫ q = x := by
    apply Over.OverMorphism.ext
    apply cover_cancel hDescent e.left he
    have hyLeft : e.left ≫ y.left = localPoint.left :=
      congrArg (fun f : X ⟶ L => f.left) hy
    change e.left ≫ (y.left ≫ q.left) = e.left ≫ x.left
    rw [← Category.assoc, hyLeft, ← hs]
  refine ⟨y,hxy,?_⟩
  intro y' hy'
  apply Over.OverMorphism.ext
  apply (cancel_mono q.left).mp
  exact congrArg (fun f : Y ⟶ Q => f.left) (hy'.trans hxy.symm)

variable (k : Type) [Field k]
  {G U J : Grp (Over (Spec (CommRingCat.of k)))}
  (i : U ⟶ G) (j : J ⟶ G)
  (Q : QuotientData k G U i) (R : QuotientData k G J j)
  (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))
  (F : G ⟶ G) (s : U ⟶ J) (hs : i ≫ F = s ≫ j)

/-- A local factorization descends through the SAME mono locus projection.
The forward direction uses exactly the two original quotient base changes. -/
theorem locus_fppf_factorization_iff
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hG : LocallyOfFiniteType G.X.hom)
    [Mono (toQuotient k Q R F s hs
      (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)).left]
    (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ Q.quotient) :
    (∃! y : T ⟶ locus k Q R F s hs
      (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P),
      y ≫ toQuotient k Q R F s hs
        (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) = x) ↔
    ∃ T' : Over (Spec (CommRingCat.of k)), ∃ e : T' ⟶ T,
    ∃ g : T' ⟶ G.X, ∃ u : T' ⟶ U.X, ∃ v : T' ⟶ J.X,
      AlgebraicFppfBackgroundR56.Fppf e.left ∧
      e ≫ x = g ≫ Q.quotientMap ∧
      g⁻¹ * (g ≫ F.hom.hom) = (u ≫ i.hom.hom) * (v ≫ j.hom.hom) := by
  constructor
  · rintro ⟨y,hy,_⟩
    obtain ⟨T',e,g,h,u,v,he,hft,hq,hp,hf⟩ :=
      EvenDTrialityLangFppfLiftsR56.locally_fppf_lifted_locus
        k i j Q R P F s hs hBackground hG T y
    refine ⟨T',e,g,u,v,he,?_,hf⟩
    rw [← hy]
    simpa only [Category.assoc] using hq
  · rintro ⟨T',e,g,u,v,he,hq,hf⟩
    let y := EvenDTrialityLangIncidenceR56.pointOfFactors k i j Q R P F s hs T' g u v hf
    have hy := EvenDTrialityLangIncidenceR56.pointOfFactors_toQuotient
      k i j Q R P F s hs T' g u v hf
    exact descend_point hDescent
      (toQuotient k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P))
      e he x y (hq.trans hy.symm)

open EvenDTrialityVaryingImagesR55 EvenDTrialityVaryingQuotientsR55
open HomogeneousQuotientSkewOrbitR8 HomogeneousQuotientSkewOrbitCoordinatesR8

/-- The original initial locus, with its chosen Q/R/P and terminal F(U),
represents the fppf-local Lang factorization condition. Its mono projection
comes from the retained original orbit factorization, not a new hypothesis. -/
theorem initial_locus_fppf_factorization_iff [IsAlgClosed k]
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (D : Data k) (r : ℕ) (F : End D.G) (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hred : IsReduced D.G.X.left) (hOrbit : ReducedOrbitImmersionInputR8.Statement k) :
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
    ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ Q.quotient),
    (∃! y : T ⟶ locus k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O,
      y ≫ toQuotient k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O = x) ↔
    ∃ T' : Over (Spec (CommRingCat.of k)), ∃ e : T' ⟶ T,
    ∃ g : T' ⟶ D.G.X, ∃ u : T' ⟶ D.U.X, ∃ v : T' ⟶ (image D (r+1)).J.X,
      AlgebraicFppfBackgroundR56.Fppf e.left ∧
      e ≫ x = g ≫ Q.quotientMap ∧
      g⁻¹ * (g ≫ F.hom.hom) =
        (u ≫ D.i.hom.hom) * (v ≫ (image D (r+1)).j.hom.hom) := by
  intro Q R P O T x
  have hmono := mono_from_preimmersion _
    (LocallyClosedSchemeFactorR8.preimmersion
      (EvenDTrialityInitialOrbitR55.initialLocusFactor D r F hpower hQuotient hred hOrbit))
  exact @locus_fppf_factorization_iff k _ D.G (image D 0).J (image D (r+1)).J
    (image D 0).j (image D (r+1)).j
    Q R P F (image D (r+1)).step (target_square D (r+1) F hpower)
    hBackground hDescent D.hft hmono T x

end Feit.EvenDTrialityLangFppfRecognitionR56
