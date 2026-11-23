import Feit.EvenDOriginalDLVarietyR57
import Feit.EvenDTrialityVaryingRegularityR55
import Feit.HomogeneousLangTranslationActionR8
import Feit.CompactSupportIsomorphismR8

/-! Ordinary comparison on the SAME constructed initial Lang locus.
The actual left/inverse-right action is compared after the retained fppf
quotient cover; descent uniqueness and the prescribed projection's mono
property prove its compatibility with the derived DL isomorphism.
The fixed published compact-support construction then transports the trace,
and the precise general-parabolic ordinary source clause identifies R.
No action, Euler-trace or ordinary comparison is a supplied outcome.
The original parabolic interpretation and literal Levi normalizer maps stay
explicit. This does not prove radical/BDR-series or family population. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalDLOrdinaryR57
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open GroupSchemeFixedPointActionR8 GeneralReductiveDLSourceR57
open EvenDTrialityVaryingImagesR55 EvenDTrialityVaryingQuotientsR55
open HomogeneousQuotientSkewOrbitR8 HomogeneousQuotientSkewOrbitCoordinatesR8
open HomogeneousLangFiberR8 HomogeneousQuotientTranslationsR8
open EvenDOriginalDLVarietyR57 ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- The literal original Levi inclusion on its actual fixed points. -/
def lowerPoint (D : Data K) (sigma : End D.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
    (E : ParabolicData (F := F) D sigma hQuotient) :
    fixedPoints K E.sigmaM →* (base K ⟶ D.G.X) where
  toFun m := m.val ≫ (E.iM ≫ E.iP).hom.hom
  map_one' := MonObj.one_comp _
  map_mul' m n := MonObj.mul_comp m.val n.val _

theorem lowerPoint_fixed (D : Data K) (sigma : End D.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
    (E : ParabolicData (F := F) D sigma hQuotient)
    (m : fixedPoints K E.sigmaM) :
    lowerPoint D sigma hQuotient E m ≫ sigma.hom.hom =
      lowerPoint D sigma hQuotient E m := by
  have hs : E.sigmaM.hom.hom ≫ (E.iM ≫ E.iP).hom.hom =
      (E.iM ≫ E.iP).hom.hom ≫ sigma.hom.hom :=
    congrArg (fun z : E.M ⟶ D.G => z.hom.hom) E.stableLevi
  have hm : m.val ≫ E.sigmaM.hom.hom = m.val := m.property
  change (m.val ≫ (E.iM ≫ E.iP).hom.hom) ≫ sigma.hom.hom =
    m.val ≫ (E.iM ≫ E.iP).hom.hom
  rw [Category.assoc, ← hs, ← Category.assoc, hm]

private theorem cover_cancel_over
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    {B : Scheme.{0}} {X Y Z : Over B} (c : X ⟶ Y)
    (hc : AlgebraicFppfBackgroundR56.Fppf c.left)
    (a b : Y ⟶ Z) (hab : c ≫ a = c ≫ b) : a = b := by
  have hs : pullback.fst c.left c.left ≫ (c.left ≫ a.left) =
      pullback.snd c.left c.left ≫ (c.left ≫ a.left) := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨h,hh,hu⟩ := hDescent c.left hc (c.left ≫ a.left) hs
  have hab' : c.left ≫ a.left = c.left ≫ b.left :=
    congrArg (fun f : X ⟶ Z => f.left) hab
  apply Over.OverMorphism.ext
  exact (hu a.left rfl).trans (hu b.left hab'.symm).symm

private theorem mono_over_of_preimmersion {B : Scheme.{0}} {X Y : Over B}
    (f : X ⟶ Y) (hf : IsPreimmersion f.left) : Mono f := by
  letI := hf
  letI : Mono f.left := inferInstance
  constructor
  intro Z a b hab
  apply Over.OverMorphism.ext
  apply (cancel_mono f.left).mp
  exact congrArg (fun g : Z ⟶ Y => g.left) hab

private theorem conjugates_of_square {C : Type*} [Category C] {X Y : C}
    (e : X ≅ Y) (a : Aut X) (b : Aut Y)
    (h : a.hom ≫ e.hom = e.hom ≫ b.hom) :
    (Aut.autMulEquivOfIso e) a = b := by
  apply Aut.ext
  change e.inv ≫ a.hom ≫ e.hom = b.hom
  rw [h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

variable (D : Data K) (r : ℕ) (sigma : End D.G)
  (hpower : D.psi ^ (r+1) = sigma)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
  (E : ParabolicData (F := F) D sigma hQuotient)

local notation "Q0" => quotientQ D r hQuotient 0
local notation "R0" => quotientR0 D r hQuotient
local notation "J0" => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (r+1)))
local notation "j0" => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (r+1)))
local notation "sF" => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.step (image D (r+1)))
local notation "hF" => target_square D (r+1) sigma hpower
local notation "W0" => factorQuotient K r D.G
  (fun d : Fin (r+1) => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (Fin.val d)))) (EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (r+1)))
  (fun d : Fin (r+1) => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (Fin.val d)))) (EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (r+1)))
  (fun d : Fin (r+1) => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.closed (image D (Fin.val d)))) (EvenDTrialityA1CubedImageSourceR55.ImageFactor.closed (image D (r+1)))
  D.hft D.hqc D.haff hQuotient 0
local notation "O0" => initialOrbit K r D.G
  (fun d : Fin (r+1) => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (Fin.val d)))) (EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (r+1)))
  (fun d : Fin (r+1) => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (Fin.val d)))) (EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (r+1)))
  (fun d : Fin (r+1) => (EvenDTrialityA1CubedImageSourceR55.ImageFactor.closed (image D (Fin.val d)))) (EvenDTrialityA1CubedImageSourceR55.ImageFactor.closed (image D (r+1)))
  D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) R0
local notation "X0" => locus K Q0 R0 sigma sF hF O0
local notation "q0" => toQuotient K Q0 R0 sigma sF hF O0
local notation "M0" => originalModel D r sigma hpower hQuotient E
local notation "Qs" => originalQuotient D r sigma hpower hQuotient E
local notation "a0" => GroupSchemeFixedPointActionR8.inclusion K sigma
local notation "b0" => lowerPoint D sigma hQuotient E

variable (cU : fixedPoints K E.sigmaM → Aut D.U)
  (cJ : fixedPoints K E.sigmaM → Aut (EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (r+1))))
  (hcU : ∀ m, Normalizes K (i := D.i) (lowerPoint D sigma hQuotient E m) (cU m).hom)
  (hcJ : ∀ m, Normalizes K (i := EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (r+1))) (lowerPoint D sigma hQuotient E m) (cJ m).hom)

/-- Existing translation action, on precisely the initial quotient choices. -/
def initialAction : (fixedPoints K sigma × fixedPoints K E.sigmaM) →* Aut X0 :=
  HomogeneousLangTranslationActionR8.action K D.i j0 Q0 R0 W0 O0
    (HomogeneousQuotientIntersectionMapR8.orbit_square K D.i j0 Q0 R0 W0)
    sigma sF hF a0 b0 cU cJ hcU hcJ
    (GroupSchemeFixedPointActionR8.inclusion_fixed K sigma)
    (lowerPoint_fixed D sigma hQuotient E)

local notation "A0" => initialAction D r sigma hpower hQuotient E cU cJ hcU hcJ

variable [IsAlgClosed K] [Algebra.IsAlgebraic F K]

/-- The derived isomorphism intertwines the actual actions. One retained
local quotient cover supplies a representative; it is cancelled by the
registered descent law, never replaced by an assumed global lift. -/
theorem initial_action_iso
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (S : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput S) :
    ∃ e : X0 ≅ (S.variety M0 Qs).obj,
      e.hom ≫ S.projection M0 Qs = q0 ∧
      ∀ x, (A0 x).hom ≫ e.hom = e.hom ≫ (S.action M0 Qs x).hom := by
  obtain ⟨e,he⟩ := initial_locus_iso hBackground hDescent
    D r sigma hpower hQuotient hOrbit E S hSource
  have hs := hSource inferInstance inferInstance M0 Qs
  letI : Mono (S.projection M0 Qs) := mono_over_of_preimmersion _ hs.1
  obtain ⟨T',c,g,h,u,v,hc,hft,hq,hp,hfactor⟩ :=
    EvenDTrialityLangFppfLiftsR56.initial_locally_fppf_lifted_locus
      K hBackground D r sigma hpower hQuotient X0 (𝟙 X0)
  have hq' : c ≫ q0 = g ≫ (QuotientData.quotientMap Q0) := by
    simpa only [Category.comp_id] using hq
  have hy : (c ≫ e.hom) ≫ S.projection M0 Qs = g ≫ (QuotientData.quotientMap Qs) := by
    rw [Category.assoc, he]
    exact hq'
  refine ⟨e,he,?_⟩
  rintro ⟨n,m⟩
  have hn := HomogeneousLangTranslationActionR8.action_on_lift K D.i j0
    Q0 R0 W0 O0
    (HomogeneousQuotientIntersectionMapR8.orbit_square K D.i j0 Q0 R0 W0)
    sigma sF hF a0 b0 cU cJ hcU hcJ
    (GroupSchemeFixedPointActionR8.inclusion_fixed K sigma)
    (lowerPoint_fixed D sigma hQuotient E) n m T' c g hq'
  have hp := hs.2.2.2 T' (c ≫ e.hom) g hy n m
  apply (cancel_mono (S.projection M0 Qs)).mp
  apply cover_cancel_over hDescent c hc
  have hjoin : (c ≫ (A0 (n,m)).hom) ≫ q0 =
      ((c ≫ e.hom) ≫ (S.action M0 Qs (n,m)).hom) ≫ S.projection M0 Qs :=
    hn.trans hp.symm
  simp only [Category.assoc, he]
  change c ≫ (A0 (n,m)).hom ≫ q0 =
    c ≫ e.hom ≫ (S.action M0 Qs (n,m)).hom ≫ S.projection M0 Qs
  simpa only [Category.assoc] using hjoin

/-- The actual finite-type initial geometry, with the previously derived
regularity fields and unchanged underlying scheme. -/
def initialGeometry (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement K) :
    Geometry K where
  obj := X0
  locallyOfFiniteType :=
    (EvenDTrialityVaryingRegularityR55.locusInput D r sigma hpower hQuotient hProduct).hYft
  quasiCompact :=
    (EvenDTrialityVaryingRegularityR55.locusInput D r sigma hpower hQuotient hProduct).hYqc
  closedDiagonal :=
    (EvenDTrialityVaryingRegularityR55.locusInput D r sigma hpower hQuotient hProduct).hYd

local instance originalLowerFinite : Finite (fixedPoints K E.sigmaM) := E.finiteLower

/-- The ordinary comparison is proved on the current locus and its literal
action, by the SAME fixed compact-support construction and prescribed R. -/
theorem initial_ordinary
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement K)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement K)
    (S : PublishedSource (F := F) (K := K)) (hSource : ConstructionInput S)
    {p : ℕ} [CharP K p] (hp : p.Prime) (C : PublishedCompactSupport K p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : OrdinaryInput S C) (ell : CoefficientPrime p)
    (beta : Irr (fixedPoints K E.sigmaM)) (n : fixedPoints K sigma) :
    FiniteBimoduleContractionR8.contract
      (eulerTrace C (initialGeometry D r sigma hpower hQuotient hProduct) ell A0)
      (beta : fixedPoints K E.sigmaM → ℂ) n =
        (S.induction M0 beta.closureValue n : ℂ) := by
  obtain ⟨e,he,ha⟩ := initial_action_iso D r sigma hpower hQuotient E
    cU cJ hcU hcJ hBackground hDescent hOrbit S hSource
  have hconj : ∀ x, (Aut.autMulEquivOfIso e) (A0 x) = S.action M0 Qs x :=
    fun x => conjugates_of_square e (A0 x) (S.action M0 Qs x) (ha x)
  have ht : eulerTrace C (initialGeometry D r sigma hpower hQuotient hProduct) ell A0 =
      eulerTrace C (S.variety M0 Qs) ell (S.action M0 Qs) := by
    funext x
    exact CompactSupportIsomorphismR8.eulerTrace_isomorphism hp C hSupport hIso
      (initialGeometry D r sigma hpower hQuotient hProduct) (S.variety M0 Qs)
      ell e A0 (S.action M0 Qs) (MonoidHom.id _) hconj x
  rw [ht]
  exact hOrdinary inferInstance inferInstance hp inferInstance M0 Qs ell beta n

end Feit.EvenDOriginalDLOrdinaryR57
