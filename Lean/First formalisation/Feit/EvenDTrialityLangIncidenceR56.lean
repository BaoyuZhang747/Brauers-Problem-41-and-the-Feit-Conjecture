import Feit.EvenDTrialityInitialOrbitR55
import Feit.HomogeneousQuotientFiberR8

/-! Lifted incidence on the SAME full-intersection quotient and Lang scheme.
Every point below is a morphism from an arbitrary test scheme. Quotient
equality is converted into an actual subgroup difference by the retained
torsor isomorphism. No global lift of an arbitrary quotient point is claimed.
The final application uses the already chosen initial quotient and actual
terminal image F(U). Fppf descent, smooth/reduced DL recognition and ordinary
cohomology interpretation remain separate INTERNAL obligations. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityLangIncidenceR56
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientFiberR8
open HomogeneousQuotientDescentR8 HomogeneousLangFiberR8
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable (k : Type) [Field k]
  {G U J : Grp (Over (Spec (CommRingCat.of k)))}
  (i : U ⟶ G) (j : J ⟶ G)
  (Q : QuotientData k G U i) (R : QuotientData k G J j)
  (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))
  (F : G ⟶ G) (s : U ⟶ J) (hs : i ≫ F = s ≫ j)

private theorem pair_iff (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (∃ h : T ⟶ G.X, g ≫ Q.quotientMap = h ≫ Q.quotientMap ∧
      h ≫ R.quotientMap = (g ≫ F.hom.hom) ≫ R.quotientMap) ↔
    ∃ u : T ⟶ U.X, ∃ v : T ⟶ J.X,
      g⁻¹ * (g ≫ F.hom.hom) = (u ≫ i.hom.hom) * (v ≫ j.hom.hom) := by
  constructor
  · rintro ⟨h,hQ,hR⟩
    obtain ⟨u,hu⟩ := (quotient_eq_iff k Q T g h).mp hQ
    obtain ⟨v,hv⟩ := (quotient_eq_iff k R T h (g ≫ F.hom.hom)).mp hR
    refine ⟨u,v,?_⟩
    rw [← hv, ← hu]
    simp only [← mul_assoc, inv_mul_cancel, one_mul]
  · rintro ⟨u,v,hf⟩
    refine ⟨g * (u ≫ i.hom.hom),
      (right_invariant_points k Q T g u).symm, ?_⟩
    apply (quotient_eq_iff k R T _ _).mpr
    refine ⟨v,?_⟩
    calc
      (g * (u ≫ i.hom.hom)) * (v ≫ j.hom.hom) =
          g * ((u ≫ i.hom.hom) * (v ≫ j.hom.hom)) := mul_assoc _ _ _
      _ = g * (g⁻¹ * (g ≫ F.hom.hom)) := congrArg (fun z => g*z) hf.symm
      _ = g ≫ F.hom.hom := by simp only [← mul_assoc, mul_inv_cancel, one_mul]

private theorem factor_square (T : Over (Spec (CommRingCat.of k)))
    (g : T ⟶ G.X) (u : T ⟶ U.X) (v : T ⟶ J.X)
    (hf : g⁻¹ * (g ≫ F.hom.hom) = (u ≫ i.hom.hom) * (v ≫ j.hom.hom)) :
    ((g * (u ≫ i.hom.hom)) ≫ P.quotientMap) ≫
      HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P =
    (g ≫ Q.quotientMap) ≫ graphMap k Q R F s hs := by
  have hv : (g * (u ≫ i.hom.hom)) * (v ≫ j.hom.hom) = g ≫ F.hom.hom := by
    rw [mul_assoc, ← hf]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  have hR := (quotient_eq_iff k R T (g * (u ≫ i.hom.hom))
    (g ≫ F.hom.hom)).mpr ⟨v,hv⟩
  rw [Category.assoc, HomogeneousQuotientIntersectionMapR8.orbit_square,
    Category.assoc, graphMap_quotient]
  simp only [prod.comp_lift, Category.assoc]
  exact congrArg₂ (fun x y => prod.lift x y)
    (right_invariant_points k Q T g u) hR

/-- A factorization of the literal Lang element constructs a point of the
actual pullback, with the original quotient and orbit representatives. -/
def pointOfFactors (T : Over (Spec (CommRingCat.of k)))
    (g : T ⟶ G.X) (u : T ⟶ U.X) (v : T ⟶ J.X)
    (hf : g⁻¹ * (g ≫ F.hom.hom) = (u ≫ i.hom.hom) * (v ≫ j.hom.hom)) :
    T ⟶ locus k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) :=
  lift k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)
    T ((g * (u ≫ i.hom.hom)) ≫ P.quotientMap) (g ≫ Q.quotientMap)
    (factor_square k i j Q R P F s hs T g u v hf)

theorem pointOfFactors_toQuotient (T : Over (Spec (CommRingCat.of k)))
    (g : T ⟶ G.X) (u : T ⟶ U.X) (v : T ⟶ J.X)
    (hf : g⁻¹ * (g ≫ F.hom.hom) = (u ≫ i.hom.hom) * (v ≫ j.hom.hom)) :
    pointOfFactors k i j Q R P F s hs T g u v hf ≫
      toQuotient k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) =
      g ≫ Q.quotientMap :=
  lift_toQuotient k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)
    T _ _ _

theorem pointOfFactors_toOrbit (T : Over (Spec (CommRingCat.of k)))
    (g : T ⟶ G.X) (u : T ⟶ U.X) (v : T ⟶ J.X)
    (hf : g⁻¹ * (g ≫ F.hom.hom) = (u ≫ i.hom.hom) * (v ≫ j.hom.hom)) :
    pointOfFactors k i j Q R P F s hs T g u v hf ≫
      toOrbit k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) =
      (g * (u ≫ i.hom.hom)) ≫ P.quotientMap :=
  lift_toOrbit k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)
    T _ _ _

/-- The converse needs the displayed lifts; it asserts no global lifting
property for arbitrary points of either homogeneous quotient. -/
theorem lifted_locus_iff (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (∃ y : T ⟶ locus k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P),
      ∃ h : T ⟶ G.X,
      y ≫ toQuotient k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) = g ≫ Q.quotientMap ∧
      y ≫ toOrbit k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) = h ≫ P.quotientMap) ↔
    ∃ u : T ⟶ U.X, ∃ v : T ⟶ J.X,
      g⁻¹ * (g ≫ F.hom.hom) = (u ≫ i.hom.hom) * (v ≫ j.hom.hom) := by
  constructor
  · rintro ⟨y,h,hyQ,hyP⟩
    apply (pair_iff k i j Q R F T g).mp
    have sq := congrArg (fun f => y ≫ f)
      (square k Q R F s hs (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P))
    simp only [← Category.assoc, hyQ, hyP] at sq
    rw [Category.assoc, HomogeneousQuotientIntersectionMapR8.orbit_square,
      Category.assoc, graphMap_quotient] at sq
    simp only [prod.comp_lift, Category.assoc] at sq
    have hQ := congrArg (fun f => f ≫ prod.fst) sq
    have hR := congrArg (fun f => f ≫ prod.snd) sq
    simp only [prod.lift_fst] at hQ
    simp only [prod.lift_snd] at hR
    exact ⟨h,hQ.symm,hR⟩
  · rintro ⟨u,v,hf⟩
    exact ⟨pointOfFactors k i j Q R P F s hs T g u v hf,
      g * (u ≫ i.hom.hom),
      pointOfFactors_toQuotient k i j Q R P F s hs T g u v hf,
      pointOfFactors_toOrbit k i j Q R P F s hs T g u v hf⟩

open EvenDTrialityVaryingImagesR55 EvenDTrialityVaryingQuotientsR55
open HomogeneousQuotientSkewOrbitR8 HomogeneousQuotientSkewOrbitCoordinatesR8

/-- The same lifted criterion on the original initial Lang locus. The
terminal subgroup is the chosen scheme image of F on U, without identifying
that image with U or assuming that arbitrary quotient points have lifts. -/
theorem initial_lifted_locus_iff (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ D.G.X) :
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
    (∃ y : T ⟶ locus k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O,
      ∃ h : T ⟶ D.G.X,
      y ≫ toQuotient k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O = g ≫ Q.quotientMap ∧
      y ≫ toOrbit k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O = h ≫ P.quotientMap) ↔
    ∃ u : T ⟶ D.U.X, ∃ v : T ⟶ (image D (r+1)).J.X,
      g⁻¹ * (g ≫ F.hom.hom) =
        (u ≫ D.i.hom.hom) * (v ≫ (image D (r+1)).j.hom.hom) := by
  exact lifted_locus_iff k (image D 0).j (image D (r+1)).j
    (quotientQ D r hQuotient 0) (quotientR0 D r hQuotient)
    (factorQuotient k r D.G
      (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient 0)
    F (image D (r+1)).step (target_square D (r+1) F hpower) T g

end Feit.EvenDTrialityLangIncidenceR56
