import Feit.EvenDTrialityLangIncidenceR56
import Feit.EvenDTrialityInitialOrbitR55

/-! Uniqueness of points on the SAME original initial Lang locus.
The accepted locally closed factorization gives a monomorphism of the
literal quotient projection. This eliminates any separate uniqueness
assumption for points constructed from different Lang factors with the
same quotient representative. No quotient choice is replaced. Reducedness
of the ambient group and the precise registered orbit input remain explicit;
fppf descent, reduced-DL recognition and cohomology comparison are not proved.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityLangUniquenessR56
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
open EvenDTrialityVaryingImagesR55 EvenDTrialityVaryingQuotientsR55
open HomogeneousQuotientSkewOrbitR8 HomogeneousQuotientSkewOrbitCoordinatesR8
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The literal projection of the original initial Lang locus is mono. -/
theorem initial_toQuotient_mono (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hred : IsReduced D.G.X.left) (hOrbit : ReducedOrbitImmersionInputR8.Statement k) :
    Mono (toQuotient k (quotientQ D r hQuotient 0) (quotientR0 D r hQuotient)
      F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G
      (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient))) := by
  letI := LocallyClosedSchemeFactorR8.preimmersion
    (EvenDTrialityInitialOrbitR55.initialLocusFactor D r F hpower hQuotient hred hOrbit)
  exact Over.mono_of_mono_left _

/-- Two original locus points with the same quotient representative agree.
In particular, the points from the retained pointOfFactors construction do
not depend on the chosen factors u/v once g is fixed. No global lift is assumed. -/
theorem initial_lift_unique (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hred : IsReduced D.G.X.left) (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (T : Over (Spec (CommRingCat.of k))) :
    let Q := quotientQ D r hQuotient 0
    let R := quotientR0 D r hQuotient
    let O := initialOrbit k r D.G
      (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient)
    ∀ (g : T ⟶ D.G.X)
      (y y' : T ⟶ locus k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O),
      y ≫ toQuotient k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O = g ≫ Q.quotientMap →
      y' ≫ toQuotient k Q R F (image D (r+1)).step
        (target_square D (r+1) F hpower) O = g ≫ Q.quotientMap → y = y' := by
  dsimp only
  intro g y y' hy hy'
  letI := initial_toQuotient_mono D r F hpower hQuotient hred hOrbit
  exact (cancel_mono (toQuotient k (quotientQ D r hQuotient 0) (quotientR0 D r hQuotient)
      F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G
      (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient)))).mp (hy.trans hy'.symm)

end Feit.EvenDTrialityLangUniquenessR56
