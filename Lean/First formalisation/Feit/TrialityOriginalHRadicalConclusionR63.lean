import Mathlib.Init
import Feit.TrialityVaryingRawActionR63
import Feit.TrialityVaryingRawTraceR63
import Feit.TrialityVaryingActionReindexR63
import Feit.TrialityOriginalRawTracePresentationR63
import Feit.TrialityOriginalOrdinaryConclusionR58
import Feit.TrialityOriginalGeometricCoordinatesR58
import Feit.EvenDOriginalProductTraceR58
import Feit.EvenDOriginalProductCommonR58
import Feit.EvenDOriginalBDRContractionR58
import Feit.EvenDOriginalBDRLocusR57
import Feit.TrialityOriginalFullCentralizerR58
import Feit.FiniteBimoduleContractionEquivalenceR8

/-! COMPLETE SOURCE WORK DRAFT, NOT ADMITTED FOR INSTALLATION.
The original prescribed triality conclusion with its radical comparison
constructed on the SAME selected witness, quotient presentations and actions.
R0 is fixed before theta/d exactly as in the passed ordinary conclusion.
Only the supplied hRadical segment is replaced by explicit fixed-original
product/parabolic, common-dual/all-torus, Taylor, centralizer-criterion, BDR
and guarded dimension domains. These are precise cited applicability inputs,
not arbitrary record inhabitants or selected trace/character outcomes.
The parameter is the public same-t construction; no parameter equality is
supplied. The final proof applies the passed ordinary conclusion once.
All parent FULL, source applicability, independent source/own and new native
gates remain. No theorem is claimed from this uncompiled draft. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalHRadicalConclusionR58

-- Literal diagnostic elaborator compiled once, outside the original proof.
-- Control reached may follow recovery; no goal/context expressions are inspected.
elab "hRadicalStageR63 " label:str : tactic => do
  liftM (m := IO) do
    IO.eprintln label.getString
    (← IO.getStderr).flush
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions
open TrialitySelectedThetaCoprimeR56
open ClassicalCompactSupportInterfaceR8
open EvenDOriginalDLVarietyR57 GeneralReductiveDLSourceR57
open TrialityOriginalTerminalFModelR58

open AlgebraicHomogeneousQuotientStatementR8
open GroupSchemeProductNormalizerR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- Identity point on the SAME literal intersection/graph pullback.
Kept outside the large original telescope so quotient records stay abstract
while the orbit and graph squares are elaborated. -/
private def identityLocusPoint (k : Type) [Field k]
    {G H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G)
    (Q : QuotientData k G H i) (R : QuotientData k G J j)
    (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))
    (F : G ⟶ G) (step : H ⟶ J) (hstep : i ≫ F = step ≫ j) :
    base k ⟶ HomogeneousLangFiberR8.locus k Q R F step hstep
      (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) :=
  HomogeneousLangFiberR8.lift k Q R F step hstep
    (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P) (base k)
    ((1 : base k ⟶ G.X) ≫ P.quotientMap)
    ((1 : base k ⟶ G.X) ≫ Q.quotientMap) (by
      rw [Category.assoc, HomogeneousQuotientIntersectionMapR8.orbit_square,
        Category.assoc, HomogeneousLangFiberR8.graphMap_quotient]
      simp only [prod.comp_lift, ← Category.assoc, MonObj.one_comp])

/-- Nonemptiness on the SAME published model, with quotient data abstract
while the existing locus isomorphism is elaborated and eliminated. -/
private theorem publishedModelNonempty
    {F k : Type} [Field F] [Fintype F] [Field k] [Algebra F k]
    [IsAlgClosed k] [Algebra.IsAlgebraic F k]
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (B : Model F k)
    (Q : QuotientData k B.G B.U (B.iU ≫ B.iP))
    (R : QuotientData k B.G B.J B.j)
    (P : QuotientData k B.G (pullback (B.iU ≫ B.iP) B.j)
      (pullback.fst (B.iU ≫ B.iP) B.j ≫ (B.iU ≫ B.iP)))
    (Published : PublishedSource (F := F) (K := k))
    (hConstruction : ConstructionInput Published) :
    Nonempty (Published.variety B Q).obj.left := by
  obtain ⟨eY, _heY⟩ := EvenDOriginalBDRLocusR57.model_locus_iso
    (F := F) (K := k) hBackground hDescent hOrbit B Q R P Published hConstruction
  let pointY : base k ⟶ (Published.variety B Q).obj :=
    identityLocusPoint k (B.iU ≫ B.iP) B.j Q R P
      B.sigma B.step B.imageFactorization.symm ≫ eY.hom
  exact ⟨pointY.left (Classical.choice (inferInstance : Nonempty (PrimeSpectrum k)))⟩

/-- The existing coordinate calculation with product points and maps abstract.
The caller supplies its already proved SAME lower-coordinate formula. -/
private theorem lowerTupleInclusion (k : Type) [Field k] (r : ℕ)
    (G L : Grp (Over (Spec (CommRingCat.of k))))
    (i : L ⟶ G) (psiL : End L) (psiG : End G)
    (hrestrict : psiL ≫ i = i ≫ psiG)
    (pointL : base k ⟶ (∏ᶜ fun _ : Fin (r + 1) => L).X)
    (b : base k ⟶ L.X)
    (hcoord : ∀ a : Fin (r + 1),
      GroupSchemeProductNormalizerR8.pointProjection k (Fin (r + 1))
        (fun _ => L) a pointL = b ≫ (psiL ^ a.val : End L).hom.hom) :
    pointL ≫ (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r + 1))
      (fun _ => G) (fun _ => L) (fun _ => i)).hom.hom =
      HomogeneousSkewLangTranslationR8.pointTuple k r G psiG (pointMap k i b) := by
  apply GroupSchemeProductNormalizerR8.underlying_hom_ext k (Fin (r + 1)) (fun _ => G)
  intro a
  have hi := congrArg (fun f => f.hom.hom)
    (HomogeneousQuotientFiniteProductR8.inclusion_projection
      k (Fin (r + 1)) (fun _ => G) (fun _ => L) (fun _ => i) a)
  change (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r + 1))
      (fun _ => G) (fun _ => L) (fun _ => i)).hom.hom ≫
      (Pi.π (fun _ : Fin (r + 1) => G) a).hom.hom =
    (Pi.π (fun _ : Fin (r + 1) => L) a).hom.hom ≫ i.hom.hom at hi
  rw [Category.assoc, hi, ← Category.assoc]
  change (GroupSchemeProductNormalizerR8.pointProjection k (Fin (r + 1))
      (fun _ => L) a pointL) ≫ i.hom.hom =
    GroupSchemeProductNormalizerR8.pointProjection k (Fin (r + 1))
      (fun _ => G) a (HomogeneousSkewLangTranslationR8.pointTuple k r G psiG
        (pointMap k i b))
  rw [hcoord, HomogeneousSkewLangTranslationR8.pointTuple_coordinate]
  have hpow := congrArg (fun f : L ⟶ G => f.hom.hom)
    (SkewEndomorphismNaturalityR8.power_square i psiL psiG hrestrict.symm a.val).symm
  change (psiL ^ a.val : End L).hom.hom ≫ i.hom.hom =
    i.hom.hom ≫ (psiG ^ a.val : End G).hom.hom at hpow
  change (b ≫ (psiL ^ a.val : End L).hom.hom) ≫ i.hom.hom =
    (b ≫ i.hom.hom) ≫ (psiG ^ a.val : End G).hom.hom
  simp only [Category.assoc, hpow]

/-- Reconstruct the SAME product point from its public coordinate equalities.
The abstract point prevents expansion of the original geometric records. -/
private theorem pointTupleOfCoordinates (k : Type) [Field k] (r : ℕ)
    (G : Grp (Over (Spec (CommRingCat.of k)))) (psi : End G)
    (pointG : base k ⟶ (∏ᶜ fun _ : Fin (r + 1) => G).X)
    (b : base k ⟶ G.X)
    (hcoord : ∀ a : Fin (r + 1),
      GroupSchemeProductNormalizerR8.pointProjection k (Fin (r + 1))
        (fun _ => G) a pointG = b ≫ (psi ^ a.val : End G).hom.hom) :
    HomogeneousSkewLangTranslationR8.pointTuple k r G psi b = pointG := by
  apply GroupSchemeProductNormalizerR8.underlying_hom_ext k (Fin (r + 1)) (fun _ => G)
  intro a
  exact (HomogeneousSkewLangTranslationR8.pointTuple_coordinate k r G psi b a).trans
    (hcoord a).symm

/-- The lower point is the SAME normal point on the literal subgroupOf element.
Only the intersection and normal-inclusion coordinates reduce, with D abstract. -/
private theorem lowerPointValue {k : Type} [Field k] {A : Type} [Group A]
    (N H : Subgroup A) [N.Normal]
    (D : TrialityOriginalPrimarySchemeSourceR50.SchemeData k N H)
    (l : N.subgroupOf H) :
    TrialityOriginalNormalTranslationR50.lowerPoint N H D l =
      D.point (⟨l.val.val, l.property⟩ : N) := by
  rfl

/-- Literal model lower point, with its Levi factor and underlying point abstract.
Both equalities are already known at the original caller. -/
private theorem modelLowerPointFactor
    {F k : Type} [Field F] [Fintype F] [Field k] [Algebra F k]
    (B : Model F k) (i : B.M ⟶ B.G) (hfactor : B.iM ≫ B.iP = i)
    (l : fixedPoints k B.sigmaM) (p : base k ⟶ B.M.X) (hp : l.val = p) :
    EvenDOriginalBDRNormalTraceR57.lowerPoint B l = p ≫ i.hom.hom := by
  calc
    EvenDOriginalBDRNormalTraceR57.lowerPoint B l =
        l.val ≫ (B.iM ≫ B.iP).hom.hom := rfl
    _ = l.val ≫ i.hom.hom :=
      congrArg (fun f : B.M ⟶ B.G => l.val ≫ f.hom.hom) hfactor
    _ = p ≫ i.hom.hom := congrArg (fun z : base k ⟶ B.M.X => z ≫ i.hom.hom) hp

local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm


/-- Reindex an existing normalization family along its proved point square.
Both inclusions and their equality are already supplied by the SAME model. -/
private theorem normalizesReindex
    {k : Type} [Field k]
    {G U : Grp (Over (Spec (CommRingCat.of k)))}
    {A B : Type*} (e : A ≃ B)
    (i iModel : U ⟶ G) (hi : iModel = i)
    (b : A → (base k ⟶ G.X)) (bModel : B → (base k ⟶ G.X))
    (c : A → CategoryTheory.Aut U)
    (hb : ∀ a, bModel (e a) = b a)
    (hc : ∀ a, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (b a) (c a).hom) (z : B) :
    HomogeneousQuotientTranslationsR8.Normalizes k
      (i := iModel) (bModel z) (c (e.symm z)).hom := by
  have hz : bModel z = b (e.symm z) :=
    (congrArg bModel (e.apply_symm_apply z)).symm.trans (hb (e.symm z))
  have hpoint : HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (bModel z) (c (e.symm z)).hom :=
    Eq.mpr (congrArg (fun p : base k ⟶ G.X =>
      HomogeneousQuotientTranslationsR8.Normalizes k
        (i := i) p (c (e.symm z)).hom) hz) (hc (e.symm z))
  exact Eq.mpr (congrArg (fun j : U ⟶ G =>
    HomogeneousQuotientTranslationsR8.Normalizes k
      (i := j) (bModel z) (c (e.symm z)).hom) hi) hpoint

/-- Transport normalization along the SAME inclusion equality, without
rewriting the concrete point or group records in the caller. -/
private theorem normalizesOfInclusionEq
    {k : Type} [Field k]
    {G U : Grp (Over (Spec (CommRingCat.of k)))}
    (i iModel : U ⟶ G) (hi : iModel = i)
    (b : base k ⟶ G.X) (s : U ⟶ U)
    (h : HomogeneousQuotientTranslationsR8.Normalizes k (i := i) b s) :
    HomogeneousQuotientTranslationsR8.Normalizes k (i := iModel) b s :=
  Eq.mpr (congrArg (fun j : U ⟶ G =>
    HomogeneousQuotientTranslationsR8.Normalizes k (i := j) b s) hi) h

/-- Re-present the SAME raw locus after its endomorphism and subgroup step
are identified. Equality elimination happens with abstract carriers and fixed
quotient data; the caller supplies only its existing three regularity witnesses. -/
private theorem rawRegularityPresentation (k : Type) [Field k]
    {G H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G)
    (Q : QuotientData k G H i) (R : QuotientData k G J j)
    (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))
    (F FModel : G ⟶ G) (step stepModel : H ⟶ J)
    (hF : FModel = F) (hStep : stepModel = step)
    (hSquare : i ≫ F = step ≫ j)
    (hft : LocallyOfFiniteType
      (HomogeneousLangFiberR8.locus k Q R F step hSquare
        (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)).hom)
    (hqc : QuasiCompact
      (HomogeneousLangFiberR8.locus k Q R F step hSquare
        (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)).hom)
    (hd : IsClosedImmersion (pullback.diagonal
      (HomogeneousLangFiberR8.locus k Q R F step hSquare
        (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)).hom)) :
    ∃ hSquareModel : i ≫ FModel = stepModel ≫ j,
      LocallyOfFiniteType
        (HomogeneousLangFiberR8.locus k Q R FModel stepModel hSquareModel
          (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)).hom ∧
      QuasiCompact
        (HomogeneousLangFiberR8.locus k Q R FModel stepModel hSquareModel
          (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)).hom ∧
      IsClosedImmersion (pullback.diagonal
        (HomogeneousLangFiberR8.locus k Q R FModel stepModel hSquareModel
          (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P)).hom) := by
  cases hF
  cases hStep
  exact ⟨hSquare, hft, hqc, hd⟩

/-- Equality of translations on the SAME literal locus follows from the
actual point pair. Quotient projection laws remove normalizer choices without
expanding the original model data in the large caller. -/
private theorem translationActionAt
    (k : Type) [Field k]
    {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    (i : U ⟶ G) (j : V ⟶ G)
    (Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G U i)
    (R : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G V j)
    (W : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G
      (GroupSchemeIntersectionR8.group k i j)
      (GroupSchemeIntersectionR8.inclusion k i j))
    (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ho : W.quotientMap ≫ orbit = Limits.prod.lift Q.quotientMap R.quotientMap)
    (F : End G) (u : U ⟶ V) (hu : i ≫ F = u ≫ j)
    {N M N' M' : Type} [Group N] [Group M] [Group N'] [Group M']
    (a : N →* (AlgebraicSchemeActionR8.base k ⟶ G.X))
    (b : M →* (AlgebraicSchemeActionR8.base k ⟶ G.X))
    (s : M → Aut U) (t : M → Aut V)
    (hs : ∀ m, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (b m) (s m).hom)
    (ht : ∀ m, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := j) (b m) (t m).hom)
    (haF : ∀ n, a n ≫ F.hom.hom = a n)
    (hbF : ∀ m, b m ≫ F.hom.hom = b m)
    (a' : N' →* (AlgebraicSchemeActionR8.base k ⟶ G.X))
    (b' : M' →* (AlgebraicSchemeActionR8.base k ⟶ G.X))
    (s' : M' → Aut U) (t' : M' → Aut V)
    (hs' : ∀ m, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (b' m) (s' m).hom)
    (ht' : ∀ m, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := j) (b' m) (t' m).hom)
    (haF' : ∀ n, a' n ≫ F.hom.hom = a' n)
    (hbF' : ∀ m, b' m ≫ F.hom.hom = b' m)
    (n : N) (m : M) (n' : N') (m' : M')
    (hA : a n = a' n') (hB : b m = b' m') :
    HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F u hu
      a b s t hs ht haF hbF (n,m) =
    HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F u hu
      a' b' s' t' hs' ht' haF' hbF' (n',m') := by
  apply Aut.ext
  apply HomogeneousLangDiagramActionR8.hom_ext k Q R F u hu orbit
  · unfold HomogeneousLangTranslationActionR8.action
    rw [HomogeneousLangDiagramActionR8.action_toOrbit,
      HomogeneousLangDiagramActionR8.action_toOrbit]
    apply congrArg (fun f : W.quotient ⟶ W.quotient =>
      HomogeneousLangFiberR8.toOrbit k Q R F u hu orbit ≫ f)
    apply HomogeneousQuotientDescentR8.hom_ext k W W.quotient
    change W.quotientMap ≫ HomogeneousQuotientTranslationsR8.translate
        k W (a n) (b m)
          (GroupSchemeIntersectionNormalizerR8.automorphism k i j
            (b m) (s m) (t m) (hs m) (ht m)).hom
          (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j
            (b m) (s m) (t m) (hs m) (ht m)) =
      W.quotientMap ≫ HomogeneousQuotientTranslationsR8.translate
        k W (a' n') (b' m')
          (GroupSchemeIntersectionNormalizerR8.automorphism k i j
            (b' m') (s' m') (t' m') (hs' m') (ht' m')).hom
          (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j
            (b' m') (s' m') (t' m') (hs' m') (ht' m'))
    rw [HomogeneousQuotientTranslationsR8.translate_fac,
      HomogeneousQuotientTranslationsR8.translate_fac, hA, hB]
  · rw [HomogeneousLangTranslationActionR8.action_toQuotient,
      HomogeneousLangTranslationActionR8.action_toQuotient]
    apply congrArg (fun f : Q.quotient ⟶ Q.quotient =>
      HomogeneousLangFiberR8.toQuotient k Q R F u hu orbit ≫ f)
    apply HomogeneousQuotientDescentR8.hom_ext k Q Q.quotient
    change Q.quotientMap ≫ HomogeneousQuotientTranslationsR8.translate
        k Q (a n) (b m) (s m).hom (hs m) =
      Q.quotientMap ≫ HomogeneousQuotientTranslationsR8.translate
        k Q (a' n') (b' m') (s' m').hom (hs' m')
    rw [HomogeneousQuotientTranslationsR8.translate_fac,
      HomogeneousQuotientTranslationsR8.translate_fac, hA, hB]

/-- Apply the existing regularity transport to the actual varying-image input.
The raw product maps and square are the literal fields' domain, before the
input is repackaged as a general skew source. -/
private theorem varyingInputRegularity
    (k : Type) [Field k]
    (D : EvenDTrialityVaryingImagesR55.Data k) (r : ℕ)
    (terminalF : End D.G) (hpower : D.psi ^ (r + 1) = terminalF)
    {N L : Type} [Group N] [Group L]
    (I : EvenDTrialityVaryingSkewSourceR55.Input D r terminalF hpower N L)
    {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
    (A : EvenDOriginalProductModelsR58.ImageParabolics
      D (Fin (r + 1)) (fun a => a.val) M ell) :
    let Hraw := fun a : Fin (r + 1) => (EvenDTrialityVaryingImagesR55.image D a.val).J
    let J0raw := (EvenDTrialityVaryingImagesR55.image D (r + 1)).J
    let iraw := fun a : Fin (r + 1) => (EvenDTrialityVaryingImagesR55.image D a.val).j
    let j0raw := (EvenDTrialityVaryingImagesR55.image D (r + 1)).j
    let targetRaw := HomogeneousQuotientSkewWordR8.targetGroup k r Hraw J0raw
    let jRaw := HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r + 1))
      (fun _ => D.G) targetRaw
      (HomogeneousQuotientSkewWordR8.targetInclusion k r D.G Hraw J0raw iraw j0raw)
    let FRaw := HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (r + 1))
      (fun _ => D.G) (fun _ => D.G)
      (HomogeneousQuotientSkewWordR8.predecessor r)
      (HomogeneousQuotientSkewWordR8.ambientStep k r D.G (Iso.refl D.G) D.psi)
    let stepRaw := HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (r + 1))
      Hraw targetRaw
      (HomogeneousQuotientSkewWordR8.predecessor r)
      (HomogeneousQuotientSkewWordR8.subgroupStep k r Hraw J0raw
        (EvenDTrialityVaryingImagesR55.transition D r)
        (fun a : Fin r => EvenDTrialityVaryingImagesR55.transition D a.val))
    let hSquareRaw := HomogeneousQuotientProductNaturalityR8.inclusion_square
      k (Fin (r + 1)) (fun _ => D.G) Hraw (fun _ => D.G) targetRaw iraw
      (HomogeneousQuotientSkewWordR8.targetInclusion k r D.G Hraw J0raw iraw j0raw)
      (HomogeneousQuotientSkewWordR8.predecessor r)
      (HomogeneousQuotientSkewWordR8.ambientStep k r D.G (Iso.refl D.G) D.psi)
      (HomogeneousQuotientSkewWordR8.subgroupStep k r Hraw J0raw
        (EvenDTrialityVaryingImagesR55.transition D r)
        (fun a : Fin r => EvenDTrialityVaryingImagesR55.transition D a.val))
      (HomogeneousQuotientSkewWordR8.step_square k r D.G Hraw J0raw iraw j0raw
        (Iso.refl D.G) D.psi
        (EvenDTrialityVaryingImagesR55.transition D r)
        (fun a : Fin r => EvenDTrialityVaryingImagesR55.transition D a.val)
        (EvenDTrialityVaryingSkewSourceR55.wrap_square D r)
        (fun a : Fin r => EvenDTrialityVaryingImagesR55.transition_square D a.val))
    let XRaw := EvenDOriginalProductRegularityR58.modelLocus
      A jRaw I.QG I.RG I.P FRaw stepRaw hSquareRaw
    LocallyOfFiniteType XRaw.hom ∧ QuasiCompact XRaw.hom ∧
      IsClosedImmersion (pullback.diagonal XRaw.hom) := by
  intro Hraw J0raw iraw j0raw targetRaw jRaw FRaw stepRaw hSquareRaw XRaw
  exact EvenDOriginalProductRegularityR58.regularity
    A jRaw I.QG I.RG I.P FRaw stepRaw hSquareRaw I.hXft I.hXqc I.hXd

/-- Transport an existing fixed-point equation along an equality of group
endomorphisms, with the point and ambient group kept abstract. -/
private theorem fixedPointOfGroupEndEq
    (k : Type) [Field k]
    {G : Grp (Over (Spec (CommRingCat.of k)))}
    {Fmodel Foriginal : End G} (hF : Fmodel = Foriginal)
    (x : base k ⟶ G.X) (hx : x ≫ Foriginal.hom.hom = x) :
    x ≫ Fmodel.hom.hom = x :=
  (congrArg (fun f : End G => x ≫ f.hom.hom) hF).trans hx

section SmallCoordinateSquare
open TrialityCoprimeOriginalLowerR47 TrialityCoprimeOriginalTransportR45
open TrialityOriginalGeometricPacketR57

variable {K k : Type} [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} {i : L ⟶ G}
  {sigma F : End G} {FL tauL : End L} {hFL : FL ≫ i=i ≫ F}
  {y0 : fixedPoints k F} {m : ℕ} {hroot : sigma^m=F}
  {hDomainG : FiniteModelSteinbergR11.Domain K k G sigma}
  [Fintype (fixedPoints k F)] [Finite (fixedPoints k FL)]
  {H : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG))}
  {theta : Irr (fixedPoints k FL)}
  (d : OriginalGeometricData k G L i sigma F FL tauL hFL y0
    (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)
    H theta m)

local notation "a0" => fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
local notation "N" => normal a0
local notation "E" => (⊤ : Subgroup (Ambient a0 ⧸ N))
local notation "alpha" => action N E d.data.upper
local notation "M" => actualTorus N H E
local notation "b" => lowerAction N H E d.data.upper d.data.upper_mem
local notation "hab" => lowerAction_val N H E d.data.upper d.data.upper_mem
local notation "RN" => EvenDOriginalAmbientFibreR44.normal alpha
local notation "RH" => EvenDOriginalAmbientFibreR44.lower alpha M b hab
local notation "psiG" => TrialityOriginalGeometricActionR57.correctedEnd (hroot:=hroot) d
local notation "psiL" => innerEnd k L d.b.val*tauL

/-- The SAME original lower-to-upper point square, in its small geometric context. -/
private theorem originalLowerUpperTupleSquare
    (hrestrict : psiL ≫ i = i ≫ psiG)
    (n : (RN).subgroupOf RH) :
    (TrialityOriginalGeometricCoordinatesR58.lowerEquiv (hroot := hroot) d n).val ≫
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          (fun _ => G) (fun _ => L) (fun _ => i)).hom.hom =
      (TrialityOriginalGeometricCoordinatesR58.upperEquiv (hroot := hroot) d
        (⟨n.val.val, n.property⟩ : RN)).val := by
  have hCoordinates := lowerTupleInclusion k (m - 1) G L i psiL psiG hrestrict
    (TrialityOriginalGeometricCoordinatesR58.lowerEquiv (hroot := hroot) d n).val
    (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
      (S := fixedPoints k F) (L := fixedPoints k FL)
      a0 H E d.data.upper d.data.upper_mem d.data.lower n).val
    (fun a => TrialityOriginalGeometricCoordinatesR58.lower_coordinate
      (hroot := hroot) d n a)
  have hRawLower := TrialityOriginalGeometricCoordinatesR58.lower_val
    (K := K) (k := k) (G := G) (L := L) (i := i) (hroot := hroot) d n
  let nl : RN := ⟨n.val.val, n.property⟩
  have hUpperTuple :
      HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) G psiG
        (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
          a0 E d.data.upper nl).val =
      (TrialityOriginalGeometricCoordinatesR58.upperEquiv (hroot := hroot) d nl).val := by
    rfl
  exact hCoordinates.trans
    ((congrArg (HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) G psiG)
      hRawLower).trans hUpperTuple)

/-- The SAME lower tuple square through an equal original Levi inclusion. -/
private theorem originalLowerTupleVia
    (hrestrict : psiL ≫ i = i ≫ psiG)
    (j : L ⟶ G) (hj : j = i) (n : (RN).subgroupOf RH) :
    (TrialityOriginalGeometricCoordinatesR58.lowerEquiv (hroot := hroot) d n).val ≫
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          (fun _ => G) (fun _ => L) (fun _ => i)).hom.hom =
      HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) G psiG
        ((TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
          (S := fixedPoints k F) (L := fixedPoints k FL)
          a0 H E d.data.upper d.data.upper_mem d.data.lower n).val ≫ j.hom.hom) := by
  have hCoordinates := lowerTupleInclusion k (m - 1) G L i psiL psiG hrestrict
    (TrialityOriginalGeometricCoordinatesR58.lowerEquiv (hroot := hroot) d n).val
    (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
      (S := fixedPoints k F) (L := fixedPoints k FL)
      a0 H E d.data.upper d.data.upper_mem d.data.lower n).val
    (fun a => TrialityOriginalGeometricCoordinatesR58.lower_coordinate
      (hroot := hroot) d n a)
  let pLower := (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
    (S := fixedPoints k F) (L := fixedPoints k FL)
    a0 H E d.data.upper d.data.upper_mem d.data.lower n).val
  have hPoint : pointMap k i pLower = pLower ≫ j.hom.hom := by
    change pLower ≫ i.hom.hom = pLower ≫ j.hom.hom
    exact congrArg (fun f : L ⟶ G => pLower ≫ f.hom.hom) hj.symm
  exact hCoordinates.trans
    (congrArg (HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) G psiG) hPoint)

end SmallCoordinateSquare

-- Proposed premise-index metadata only; independent review is required.
-- This component exclusion does not alter explicit applications or kernel checks.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "original_selected_bdr_coprime"

set_option maxHeartbeats 800000 in
set_option pp.maxSteps 1000 in
set_option pp.deepTerms false in
set_option pp.deepTerms.threshold 8 in
/-- SAME original conclusion, with the radical comparison derived from the
fixed actual geometry and precisely cited source domains. -/
theorem original_selected_bdr_coprime
(K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k] [Algebra.IsAlgebraic K k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (sigma F : End G)
  (m : ℕ) (hroot : sigma^m=F)
  (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
  [Fintype (fixedPoints k F)]

{X : Type} [MulAction (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomainL : FiniteModelSteinbergR11.Domain K k (D.group x) FL)
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a n).val=pointEnd k (representative a) n.val)


{TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)


(t : TD)


    (y0 : fixedPoints k F) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x,
      dualOperator ⟨⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl ((fixedMap k (D.inclusion x) FL F hFL) b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤ →* Q)
    (hq : q.ker=((fixedMap k (D.inclusion x) FL F hFL)).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (U : Grp (Over (Spec (CommRingCat.of k)))) (iU : U ⟶ G)
    (hiU : IsClosedImmersion iU.hom.hom.left)
    (hGft : LocallyOfFiniteType G.X.hom) (hGqc : QuasiCompact G.X.hom)
    (hGaff : IsAffine G.X.left)
    (hAffineImage : EvenDTrialityA1CubedImageSourceR55.AffineImageStatement k)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (P0 : Grp (Over (Spec (CommRingCat.of k))))
    (iP : P0 ⟶ G) (iUP : U ⟶ P0) (iM : D.group x ⟶ P0)
    (hUFactor : iUP ≫ iP = iU)
    (hLeviSquare : iM ≫ iP = D.inclusion x)
    (hReductive : Reductive k G)
    (hParabolicVariety : ConnectedGroupVariety k P0)
    (hLeviVariety : ConnectedGroupVariety k (D.group x))
    (hClosedP : IsClosedImmersion iP.hom.hom.left)
    (hClosedM : IsClosedImmersion iM.hom.hom.left)
    (hComplete : CompleteQuotient
      (EvenDTrialityA1CubedQuotientSourceR55.closedQuotient k iP hClosedP
        hGft hGqc hGaff hQuotient).quotient)
    (hParabolicRadical : IsUnipotentRadical iUP)
    (leviProduct : U.X ⨯ (D.group x).X ≅ P0.X)
    (hLeviProduct : ∀ (T : Over (Spec (CommRingCat.of k)))
      (u : T ⟶ U.X) (l : T ⟶ (D.group x).X),
      prod.lift u l ≫ leviProduct.hom =
        (u ≫ iUP.hom.hom) * (l ≫ iM.hom.hom))
    (Published : PublishedSource (F := K) (K := k))
    (hConstruction : ConstructionInput Published)
    (haorder : orderOf (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=m) :
    let D0 : EvenDTrialityVaryingImagesR55.Data k := {
      U := U, G := G, i := iU, psi := F, hi := hiU,
      hft := hGft, hqc := hGqc, haff := hGaff, hImage := hAffineImage }
    let E0 : ParabolicData (F := K) D0 F hQuotient := {
      P := P0, M := D.group x, iP := iP, iU := iUP, iM := iM,
      factor := hUFactor, sigmaM := FL,
      reductive := hReductive, parabolicVariety := hParabolicVariety,
      leviVariety := hLeviVariety, closedP := hClosedP, closedM := hClosedM,
      complete := hComplete, radical := hParabolicRadical,
      leviProduct := leviProduct, leviProduct_apply := hLeviProduct,
      positiveFrobenius := by
        have hm : 0 < m := by
          rw [← haorder]
          exact orderOf_pos _
        simpa only [hroot] using
          FiniteModelSteinbergPowerR11.domain_power K k G sigma hDomainG m hm,
      stableLevi := by
        simpa only [← hLeviSquare, Category.assoc] using hFL,
      finiteUpper := inferInstance, finiteLower := inferInstance }
    let R0 := Published.induction (terminalModel D0 F hQuotient E0)
    ∀(dualLevi : Subgroup TD) (semisimple : Set TD)
    (upperSeries : TD → Set (Irr (fixedPoints k F)))
    (hDL : ∀ s ∈ semisimple, FD s = s →
      Subgroup.centralizer ({s} : Set TD) ⊓ SkewFixedPoints.fixedSubgroup FD ≤ dualLevi →
      ∀ xi : Irr (fixedPoints k F), xi ∈ upperSeries s →
      ∃ signBool : Bool, ∃! beta : Irr (fixedPoints k FL), beta ∈ series s ∧
        ∀ n, xi n = ((-1 : cyclotomicClosure)^signBool.toNat * R0 beta.closureValue n : ℂ))
    (hGalois : ∀ s ∈ semisimple, FD s = s →
      ∀ beta : Irr (fixedPoints k FL), beta ∈ series s →
      ∀ (gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
        R0 (fun y => gamma (beta.closureValue y)) n = gamma (R0 beta.closureValue n))
    (ht : t ∈ semisimple) (hFt : FD t = t)
    (connected : Subgroup TD)
    (hconnected : Subgroup.centralizer ({t} : Set TD) = connected)
    (hLevi : connected ≤ dualLevi)
    (chi : Irr (fixedPoints k F)) (hmember : chi ∈ upperSeries t)
    (hR : ∀ (a : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x) beta,
      beta∈series t → ∀ n,
      R0 (Irr.automorphism ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) a) beta).closureValue n=
        R0 beta.closureValue ((originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a.val).symm n))
    (phi : MulAut (fixedPoints k F)) (period : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi period)
    (hsub : Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=Subgroup.zpowers (phi^selectedPower phi chi))
    {p : ℕ} [CharP k p]
    (qSize rootCount : ℕ) (hqSize : 1 < qSize)
    (hrootCount : rootCount=0 ∨ rootCount=1 ∨ rootCount=3)
    (hS : TrialityOriginalFiniteOrderProperR50.primePart p
      (Nat.card (fixedPoints k F))=qSize^12)
    (hL : TrialityOriginalFiniteOrderProperR50.primePart p
      (Nat.card (fixedPoints k FL))=qSize^rootCount),
    let choice := selected k F FL FD dualLevi semisimple upperSeries series R0 hDL hGalois t ht hFt connected hconnected hLevi chi hmember
    let H := (((SelectorStabilizerGeometryR2.automorphisms choice.val.2).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper)).map (MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype)
    let d := TrialityOriginalGeometricPacketR57.original_geometric_data K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R0 chi choice.val.2 choice.val.1.toNat choice.property.1 choice.property.2.1
      choice.property.2.2.2 hR phi period recognition hsub H rfl haorder
    let a0 := FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
    let E : Subgroup (Ambient a0 ⧸ normal a0) := ⊤
    let am := action (normal a0) E d.data.upper
    let bm := TrialityCoprimeOriginalLowerR47.lowerAction
      (normal a0) H E d.data.upper d.data.upper_mem
    let hbm := TrialityCoprimeOriginalLowerR47.lowerAction_val
      (normal a0) H E d.data.upper d.data.upper_mem
    let Nm := EvenDOriginalAmbientFibreR44.normal am
    let Hm := EvenDOriginalAmbientFibreR44.lower am
      (actualTorus (normal a0) H E) bm hbm
    let psiD := TrialityOriginalGeometricActionR57.correctedEnd (hroot:=hroot) d
    let Dd := withEnd D0 psiD
    let Ed := parabolicWithEnd D0 F hQuotient E0 psiD
    let hpower : psiD ^ (m - 1 + 1) = F := by
      have hm : 0 < m := by
        rw [← haorder]
        exact orderOf_pos _
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hm)]
      exact d.ambient_power
    let cU := EvenDOriginalLeviRadicalActionR57.leviRadical
      (F := K) (K := k) Dd F hQuotient Ed
    let hcU := EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
      (F := K) (K := k) Dd F hQuotient Ed
    let skew : TrialityOriginalSkewSourceR50.SkewData k Nm (Nm.subgroupOf Hm) :=
      set_option backward.isDefEq.respectTransparency true in
      let eN := TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
        a0 E d.data.upper
      let eL := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower
      EvenDOriginalDLOperatorR57.varying (F := K) (K := k)
        Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU eN eL
    ∀(hLeviNormalizes : ∀ l : base k ⟶ (D.group x).X,
      ∃ c : Aut U, HomogeneousQuotientTranslationsR8.Normalizes k
        (i:=iU) (pointMap k (D.inclusion x) l) c.hom)
    (hPred : IsReduced (CyclicEndomorphismFixedR8.product G (m-1+1)).X.left)
    (V : Grp (Over (Spec (CommRingCat.of k))))
    (j : V ⟶ CyclicEndomorphismFixedR8.product G (m-1+1))
    (hj : IsClosedImmersion j.hom.hom.left)
    (qImage : CyclicEndomorphismFixedR8.product U (m-1+1) ⟶ V)
    (hImageSquare : qImage ≫ j=
      SkewEndomorphismNaturalityR8.productMap iU (m-1+1) ≫
        SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G)
          (TrialityOriginalGeometricActionR57.correctedEnd (hroot:=hroot) d) (m-1+1))
    (hImageInjective : Function.Injective qImage.hom.hom.left.appTop)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
    (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hPublishedOrdinary : OrdinaryInput Published C),
    let hOrdinary : ∀ beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
      a0 H E d.data.upper d.data.upper_mem d.data.lower (series t),
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).target ell
          (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
        (beta : _ → ℂ)=TrialityOriginalCoprimeSourceR50.ordinary
          a0 H E d.data.upper d.data.upper_mem d.data.lower R0 beta := by
      trace "FEIT_ORDINARY_BOUNDARY 50_HORDINARY_PROOF_ENTRY"
      intro beta _
      trace "FEIT_ORDINARY_BOUNDARY 60_AFTER_HORDINARY_INTRO"
      let eN := TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
        a0 E d.data.upper
      let eL := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower
      funext n
      have h := EvenDOriginalDLOperatorR57.varying_ordinary (F := K) (K := k)
        Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU eN eL
        hBackground hDescent hOrbit Published hConstruction hp C hSupport hIso
        hPublishedOrdinary ell beta n
      trace "FEIT_ORDINARY_BOUNDARY 70_AFTER_HORDINARY_PARENT_APPLICATION"
      have hModel := original_induction_withEnd_eq
        D0 F hQuotient E0 psiD (m - 1) hpower Published
      trace "FEIT_ORDINARY_BOUNDARY 75_AFTER_HMODEL_CONSTRUCTION"
      have hValue := congrArg
        (fun (T : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
            (fixedPoints k F → cyclotomicClosure)) =>
          (T (VirtualFiberProduct.pullbackIrr eL.symm beta).closureValue (eN n) : ℂ))
        hModel
      have hFinal := h.trans hValue
      trace "FEIT_ORDINARY_BOUNDARY 80_AFTER_HORDINARY_INDUCTION_IDENTIFICATION"
      simpa only [eN, eL, TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv_apply,
        TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label,
        TrialityOriginalCoprimeSourceR50.ordinary] using! hFinal
      trace "FEIT_HRADICAL_BOUNDARY 85_AFTER_HORDINARY_FINAL_SIMPA"
    let psiL : End (D.group x) := GroupSchemeInnerEndR12.innerEnd k (D.group x) d.b.val * tauL
    let hrestrict : psiL ≫ D.inclusion x = D.inclusion x ≫ psiD := by
      have h := FiniteModelFixedInclusionR12.corrected_intertwines k
        (D.inclusion x) tauL (GroupSchemeInnerEndR12.innerEnd k G y0.val * sigma)
        hsquare d.b.val
      simpa only [psiL, psiD, TrialityOriginalGeometricActionR57.correctedEnd,
        map_mul, mul_assoc] using h
    let hpowerL : psiL ^ (m - 1 + 1) = FL := by
      have hm : 0 < m := by
        rw [← d.data.quotient_order]
        exact orderOf_pos _
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hm)]
      exact d.levi_power

    ∀(Aconst : Feit.EvenDOriginalProductModelsR58.ImageParabolics
  Dd (Fin (m - 1 + 1)) (fun _ => 0) (D.group x) (D.inclusion x))
(Avary : Feit.EvenDOriginalProductModelsR58.ImageParabolics
  Dd (Fin (m - 1 + 1)) (fun a => a.val) (D.group x) (D.inclusion x))
(hProdReductive : Feit.GeneralReductiveDLSourceR57.Reductive k
  (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G))
(hConstParabolic : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k
  (∏ᶜ Aconst.P))
(hVaryParabolic : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k
  (∏ᶜ Avary.P))
(hProdLevi : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k
  (∏ᶜ fun _ : Fin (m - 1 + 1) => D.group x))
(hConstComplete : Feit.GeneralReductiveDLSourceR57.CompleteQuotient
  (Feit.EvenDOriginalProductModelsR58.parabolicQuotient Aconst hQuotient).quotient)
(hVaryComplete : Feit.GeneralReductiveDLSourceR57.CompleteQuotient
  (Feit.EvenDOriginalProductModelsR58.parabolicQuotient Avary hQuotient).quotient)
(hConstRadical : Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical
  (Feit.HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
    Aconst.P (fun _ => Dd.U) Aconst.iU))
(hVaryRadical : Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical
  (Feit.HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
    Avary.P
    (fun a : Fin (m - 1 + 1) => (Feit.EvenDTrialityVaryingImagesR55.image Dd a.val).J)
    Avary.iU))
(hProdPositive : Feit.FiniteModelSteinbergR11.Domain K k
  (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G)
  (Feit.HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (m - 1 + 1))
    (fun _ => Dd.G) (fun _ => Dd.G)
    (Feit.HomogeneousQuotientSkewWordR8.predecessor (m - 1))
    (Feit.HomogeneousQuotientSkewWordR8.ambientStep
      k (m - 1) Dd.G (Iso.refl Dd.G) Dd.psi))),
    let instTerminalUpperFinite : Finite (fixedPoints k F) := E0.finiteUpper
    let instTerminalLowerFinite : Finite (fixedPoints k FL) := E0.finiteLower
    let B0 := @EvenDOriginalProductModelsR58.constantProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      Dd (m - 1) (D.group x) (D.inclusion x) psiL hrestrict F FL hpower hpowerL
      instTerminalUpperFinite instTerminalLowerFinite
      Aconst hQuotient hProdReductive hConstParabolic hProdLevi hConstComplete
      hConstRadical hProdPositive V j hj qImage hImageSquare hImageInjective
    let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      Dd (m - 1) (D.group x) (D.inclusion x) psiL hrestrict F FL hpower hpowerL
      instTerminalUpperFinite instTerminalLowerFinite
      Avary hQuotient hProdReductive hVaryParabolic hProdLevi hVaryComplete
      hVaryRadical hProdPositive
    let primal := @EvenDOriginalProductCommonR58.commonParabolics
      K k (inferInstance : Field K) (inferInstance : Fintype K)
      (inferInstance : Field k) (inferInstance : Algebra K k)
      Dd (m - 1) (D.group x) (D.inclusion x) psiL hrestrict F FL hpower hpowerL
      instTerminalUpperFinite instTerminalLowerFinite
      Aconst Avary hQuotient hProdReductive hConstParabolic hVaryParabolic
      hProdLevi hConstComplete hVaryComplete hConstRadical hVaryRadical
      hProdPositive V j hj qImage hImageSquare hImageInjective

    let eN0 : Nm ≃* fixedPoints k B0.sigma :=
      (TrialityOriginalGeometricCoordinatesR58.upperEquiv (hroot := hroot) d).trans
        (MulEquiv.subgroupCongr (congrArg (fixedPoints k)
          (HomogeneousQuotientSkewWordR8.groupMap_eq_skew
            k (m - 1) G (1 : Aut G) psiD).symm))
    let eL0 : Nm.subgroupOf Hm ≃* fixedPoints k B0.sigmaM :=
      (TrialityOriginalGeometricCoordinatesR58.lowerEquiv (hroot := hroot) d).trans
        (MulEquiv.subgroupCongr (congrArg (fixedPoints k)
          (HomogeneousQuotientSkewWordR8.groupMap_eq_skew
            k (m - 1) (D.group x) (1 : Aut (D.group x)) psiL).symm))
    let eN1 : Nm ≃* fixedPoints k B1.sigma := eN0
    let eL1 : Nm.subgroupOf Hm ≃* fixedPoints k B1.sigmaM := eL0

    let qL : Nm.subgroupOf Hm ≃* fixedPoints k FL :=
      Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        (S := fixedPoints k F) (L := fixedPoints k FL)
        a0 H E d.data.upper d.data.upper_mem d.data.lower
    let piL : fixedPoints k B0.sigmaM ≃* fixedPoints k FL := eL0.symm.trans qL
    ∀(B0star : Feit.GeneralReductiveDLSourceR57.Model K k)
(B1star : Feit.GeneralReductiveDLSourceR57.Model K k)
[instGmComm : IsCommMonObj (Feit.OriginalBDRActualTorusDataR57.Gm k).X]
(unitCoordinates : Feit.OriginalBDRActualTorusDataR57.UnitCoordinates k)
(rootsID : Feit.OriginalBDRActualTorusDataR57.RootsOfUnityIdentification k p)
(Tbase : Grp (Over (Spec (CommRingCat.of k))))
(TbaseStar : Grp (Over (Spec (CommRingCat.of k))))
[instTbaseComm : IsCommMonObj Tbase.X]
[instTbaseStarComm : IsCommMonObj TbaseStar.X]
(iTbase : Tbase ⟶ B0.M)
(iTbaseStar : TbaseStar ⟶ B0star.M)
(RootIndex : Type)
(DualRootIndex : Type)
[instFiniteRootIndex : Finite RootIndex]
[instFiniteDualRootIndex : Finite DualRootIndex]
(LdualScheme : Grp (Over (Spec (CommRingCat.of k))))
(FLstar : End LdualScheme)
(psiLstar : End LdualScheme)
(hDualPower : psiLstar ^ m = FLstar)
(eTD : (base k ⟶ LdualScheme.X) ≃* dualLevi)
(hTD_F : ∀ y : base k ⟶ LdualScheme.X,
  (eTD (pointEnd k FLstar y)).val = FD (eTD y).val)
(eStar : B0star.M ≅
  Feit.CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1))
(hStar : B0star.sigmaM ≫ eStar.hom = eStar.hom ≫
  Feit.TrialityOriginalDualCycleR51.dualPhi
    k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)
(Tfactor : Grp (Over (Spec (CommRingCat.of k))))
(TfactorStar : Grp (Over (Spec (CommRingCat.of k))))
[instTfactorStarComm : IsCommMonObj TfactorStar.X]
(iFactor : Tfactor ⟶ D.group x)
(iFactorStar : TfactorStar ⟶ LdualScheme)
(factorDelta : Feit.OriginalBDRActualTorusDataR57.Characters k Tfactor ≃+
  Feit.OriginalBDRActualTorusDataR57.Cocharacters k TfactorStar)
(factorTori : Feit.OriginalBDRActualTorusDataR57.TorusFamily K k
  iFactor iFactorStar FL FLstar factorDelta p)
(dict : Feit.OriginalBDRDesignatedSourceR57.CommonDualDictionary
  B0 B1 B0star B1star unitCoordinates Tbase TbaseStar iTbase iTbaseStar
  RootIndex DualRootIndex p)
(hDictPrimal : dict.primal = primal),
    let hmPositive : 0 < m := by
      rw [← d.data.quotient_order]
      exact orderOf_pos _
    let hDualReturn : FLstar =
        TrialityOriginalRotatedPointsR51.originalF
          k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar := by
      change FLstar = (psiLstar ^ (m - 1 + 1) : End LdualScheme)
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hmPositive)]
      exact hDualPower.symm
    let factorCast := MulEquiv.subgroupCongr (congrArg (fixedPoints k) hDualReturn)
    let cycleFixed := TrialityOriginalDualCycleR51.fixedEquiv
      k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar
      (by
        change (𝟙 LdualScheme) ≫ psiLstar = psiLstar ≫ (𝟙 LdualScheme)
        simp only [Category.id_comp, Category.comp_id])
    let starTo := FiniteModelFixedInclusionR12.fixedMap k eStar.hom
      B0star.sigmaM
      (TrialityOriginalDualCycleR51.dualPhi k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)
      hStar
    let piStar : fixedPoints k B0star.sigmaM →* fixedPoints k FLstar :=
      factorCast.symm.toMonoidHom.comp (cycleFixed.symm.toMonoidHom.comp starTo)

    ∀(hOriginalSeries : ∀ s : fixedPoints k FLstar,
  series (eTD s.val).val =
    Feit.OriginalBDRActualTorusDataR57.rationalSeries Published
      unitCoordinates p rootsID factorDelta factorTori s)
(hTaylor88 : ∀ s : fixedPoints k B0star.sigmaM,
  Feit.OriginalBDRDesignatedSourceR57.PrimeToPSemisimple (D := B0star) p s →
  ∀ theta : Feit.Irr (fixedPoints k FL),
    theta ∈ Feit.OriginalBDRActualTorusDataR57.rationalSeries Published
      unitCoordinates p rootsID factorDelta factorTori (piStar s) ↔
    Feit.VirtualFiberProduct.pullbackIrr piL theta ∈
      @Feit.OriginalBDRActualTorusDataR57.rationalSeries
        K k (inferInstance : Field K) (inferInstance : Fintype K)
        (inferInstance : Field k) (inferInstance : Algebra K k) instGmComm
        B0.M B0star.M Tbase TbaseStar instTbaseStarComm
        iTbase iTbaseStar B0.sigmaM B0star.sigmaM B0.finiteLower
        Published unitCoordinates p rootsID dict.roots.delta dict.tori s)
(hSemisimpleOrder : ∀ s ∈ semisimple, FD s = s →
  ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ s ^ n = 1)
(GdualScheme : Grp (Over (Spec (CommRingCat.of k))))
(iLstar : LdualScheme ⟶ GdualScheme) (psiGstar : End GdualScheme)
(hDualRestrict : psiLstar ≫ iLstar = iLstar ≫ psiGstar)
(hPsiGeometric : Function.Bijective (pointEnd k psiGstar))
(eAmbient : (base k ⟶ GdualScheme.X) ≃* TD)
(hLeviCoordinates : ∀ y,
  eAmbient (GroupSchemeNormTransportR12.pointMap k iLstar y) = (eTD y).val)
(eG : B0star.G ≅ CyclicEndomorphismFixedR8.product GdualScheme (m - 1 + 1))
(hDualLeviSquare : (B0star.iM ≫ B0star.iP) ≫ eG.hom =
  eStar.hom ≫ HomogeneousQuotientFiniteProductR8.inclusion k
    (Fin (m - 1 + 1)) (fun _ => GdualScheme) (fun _ => LdualScheme) (fun _ => iLstar))
(hCentralizerCriterion :
  TrialityOriginalFullCentralizerR58.GeometricCentralizerCriterion B0star p)
(hNormalComparisonDomain :
  ∀ s : fixedPoints k B0star.sigmaM,
  ∀ Q0 : QuotientData k B0.G B0.U (B0.iU ≫ B0.iP),
  ∀ Q1 : QuotientData k B1.G B1.U (B1.iU ≫ B1.iP),
    OriginalBDRDesignatedSourceR57.NormalComparisonInput Published C
      unitCoordinates rootsID B0 B1 B0star B1star
      Tbase TbaseStar iTbase iTbaseStar RootIndex DualRootIndex dict s Q0 Q1)
(hNatDimension0 :
  ∀ Q : QuotientData k B0.G B0.U (B0.iU ≫ B0.iP),
    let Y := (Published.variety B0 Q).obj
    LocallyOfFiniteType Y.hom → QuasiCompact Y.hom → Nonempty Y.left →
      ∃ d : ℕ, topologicalKrullDim Y.left = (d : WithBot ℕ∞))
(hNatDimension1 :
  ∀ Q : QuotientData k B1.G B1.U (B1.iU ≫ B1.iP),
    let Y := (Published.variety B1 Q).obj
    LocallyOfFiniteType Y.hom → QuasiCompact Y.hom → Nonempty Y.left →
      ∃ d : ℕ, topologicalKrullDim Y.left = (d : WithBot ℕ∞))
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J),
    ∃ (b : Bool) (theta : Irr (fixedPoints k FL))
      (P : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization
        (characterStabilizer chi)),
      b=choice.val.1 ∧ theta=choice.val.2 ∧ theta∈series t ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^b.toNat*R0 theta.closureValue n : ℂ)) ∧
      chi.field≤theta.field ∧ P.pair.alpha.field=theta.field := by
  trace "FEIT_HRADICAL_BOUNDARY 90_PUBLIC_PROOF_ENTRY"
  classical
  intro D0 E0 R0 dualLevi semisimple upperSeries hDL hGalois ht hFt connected
    hconnected hLevi chi hmember hR phi period recognition hsub p instChar
    qSize rootCount hqSize hrootCount hS hL
    choice H d a0 E am bm hbm Nm Hm psiD Dd Ed hpower cU hcU skew
    hLeviNormalizes hPred V j hj qImage hImageSquare hImageInjective hOrbit
    C ell hp hInt hSupport hIso hPublishedOrdinary hOrdinary
    psiL hrestrict hpowerL Aconst Avary hProdReductive hConstParabolic hVaryParabolic
    hProdLevi hConstComplete hVaryComplete hConstRadical hVaryRadical hProdPositive
    instTerminalUpperFinite instTerminalLowerFinite B0 B1
    primal eN0 eL0 eN1 eL1 qL piL B0star
    B1star instGmComm unitCoordinates rootsID Tbase TbaseStar instTbaseComm instTbaseStarComm
    iTbase iTbaseStar RootIndex DualRootIndex instFiniteRootIndex instFiniteDualRootIndex LdualScheme FLstar
    psiLstar hDualPower eTD hTD_F eStar hStar Tfactor TfactorStar
    instTfactorStarComm iFactor iFactorStar factorDelta factorTori dict hDictPrimal hmPositive
    hDualReturn factorCast cycleFixed starTo piStar hOriginalSeries hTaylor88 hSemisimpleOrder
    GdualScheme iLstar psiGstar hDualRestrict hPsiGeometric eAmbient hLeviCoordinates eG
    hDualLeviSquare hCentralizerCriterion hNormalComparisonDomain hNatDimension0 hNatDimension1 hBrauer
  trace "FEIT_HRADICAL_BOUNDARY 100_AFTER_PUBLIC_INTROS"
  have buildSource := TrialityOriginalGeometricSourceR57.originalSource
    (hroot := hroot) d iU hsquare hLeviNormalizes hiU
    hGft hGqc hGaff hPred V j hj qImage hImageSquare hImageInjective
    hQuotient hOrbit phi chi hsub (series t) choice.property.1
    R0 choice.val.1.toNat choice.property.2.1
    (hGalois t ht hFt choice.val.2 choice.property.1) (p := p)
  -- Builtin extraction from the PUBLIC function TYPE, not from its opaque result.
  -- If that type has already zeta-reduced, stop here; do not substitute a new Dm.
  extract_lets (config := {
    descend := false, onlyGivenNames := true, merge := false }) Dm at buildSource
  trace "FEIT_HRADICAL_BOUNDARY 110_AFTER_SOURCE_TYPE_LET_EXTRACTION"

  let Q0 := Dm.Q
  let R0raw := Dm.R
  let W0 := Dm.W
  let a0raw := Dm.point
  let b0raw := TrialityOriginalNormalTranslationR50.lowerPoint Nm Hm Dm
  let s0raw := TrialityOriginalNormalDLR50.radicalOnLower Nm Hm Dm
  let t0raw := TrialityOriginalNormalDLR50.imageOnLower Nm Hm Dm
  let hs0raw := TrialityOriginalNormalDLR50.radical_normalizes Nm Hm Dm
  let ht0raw := TrialityOriginalNormalDLR50.image_normalizes Nm Hm Dm
  let ha0raw := Dm.fixed_point
  let hb0raw := TrialityOriginalNormalTranslationR50.lowerPoint_fixed Nm Hm Dm

  have hOrbit0 : Dm.orbit =
      HomogeneousQuotientIntersectionMapR8.orbit k Dm.i Dm.j Q0 R0raw W0 := by
    apply HomogeneousQuotientDescentR8.hom_ext k W0
    exact Dm.orbit_square.trans
      (HomogeneousQuotientIntersectionMapR8.orbit_square k
        Dm.i Dm.j Q0 R0raw W0).symm
  letI : IsClosedImmersion j.hom.hom.left := hj
  letI : Mono j := GroupSchemeImageAutomorphismR8.inclusion_mono k j
  have hStep0 : Dm.step = qImage := by
    apply (cancel_mono j).1
    exact Dm.step_square.symm.trans hImageSquare.symm

  let O0 := HomogeneousQuotientIntersectionMapR8.orbit k
    Dm.i Dm.j Q0 R0raw W0
  have hft0raw : LocallyOfFiniteType
      (HomogeneousLangFiberR8.locus k Q0 R0raw Dm.F Dm.step Dm.step_square O0).hom := by
    exact (congrArg
      (fun o : Dm.W.quotient ⟶ Dm.Q.quotient ⨯ Dm.R.quotient =>
        LocallyOfFiniteType (HomogeneousLangFiberR8.locus k Dm.Q Dm.R Dm.F Dm.step Dm.step_square o).hom) hOrbit0).mp Dm.finiteType
  have hqc0raw : QuasiCompact
      (HomogeneousLangFiberR8.locus k Q0 R0raw Dm.F Dm.step Dm.step_square O0).hom := by
    exact (congrArg
      (fun o : Dm.W.quotient ⟶ Dm.Q.quotient ⨯ Dm.R.quotient =>
        QuasiCompact (HomogeneousLangFiberR8.locus k Dm.Q Dm.R Dm.F Dm.step Dm.step_square o).hom) hOrbit0).mp Dm.quasiCompact
  have hd0raw : IsClosedImmersion (pullback.diagonal
      (HomogeneousLangFiberR8.locus k Q0 R0raw Dm.F Dm.step Dm.step_square O0).hom) := by
    exact (congrArg
      (fun o : Dm.W.quotient ⟶ Dm.Q.quotient ⨯ Dm.R.quotient =>
        IsClosedImmersion (pullback.diagonal (HomogeneousLangFiberR8.locus k Dm.Q Dm.R Dm.F Dm.step Dm.step_square o).hom)) hOrbit0).mp Dm.closedDiagonal
  trace "FEIT_HRADICAL_BOUNDARY 111_AFTER_RAW_REGULARITY"

  -- The original t belongs to the ORIGINAL dual Levi, without a new premise.
  have htLevi : t ∈ dualLevi := by
    apply hLevi
    rw [← hconnected]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl

  let tPoint : base k ⟶ LdualScheme.X := eTD.symm ⟨t, htLevi⟩
  have htPoint : (eTD tPoint).val = t :=
    congrArg Subtype.val (eTD.apply_symm_apply ⟨t, htLevi⟩)
  have htPointFixed : pointEnd k FLstar tPoint = tPoint := by
    apply eTD.injective
    apply Subtype.ext
    rw [hTD_F, htPoint, hFt]
  let sFactor : fixedPoints k FLstar := ⟨tPoint, htPointFixed⟩
  have hFactorParameter : (eTD sFactor.val).val = t := htPoint

  let sCycle := cycleFixed (factorCast sFactor)
  trace "FEIT_HRADICAL_BOUNDARY 111A_AFTER_SAME_FACTOR_PARAMETER"

  -- Use the public SAME-t constructor, with its literal tuple certificate.
  let parameterData := TrialityOriginalFullCentralizerR58.originalParameter
    (F := K) (k := k) (TD := TD)
    B0star m hmPositive LdualScheme psiLstar FLstar hDualPower
    dualLevi FD eTD hTD_F eStar hStar ⟨t, htLevi⟩ hFt
  let dualParameter : fixedPoints k B0star.sigmaM := parameterData.val
  have hCentralizerPair :=
    TrialityOriginalFullCentralizerR58.original_parameter_full_centralizer
      (F := K) (k := k) (TD := TD)
      (B0star := B0star) (m := m) (hmPositive := hmPositive)
      (LdualScheme := LdualScheme) (psiLstar := psiLstar) (FLstar := FLstar)
      (hDualPower := hDualPower) (dualLevi := dualLevi) (FD := FD)
      (eTD := eTD) (hTD_F := hTD_F) (eStar := eStar) (hStar := hStar)
      (GdualScheme := GdualScheme) (iLstar := iLstar) (psiGstar := psiGstar)
      (hDualRestrict := hDualRestrict) (hPsiGeometric := hPsiGeometric)
      (eAmbient := eAmbient) (hLeviCoordinates := hLeviCoordinates)
      (eG := eG) (hDualLeviSquare := hDualLeviSquare)
      (p := p) (hp := hp) (semisimple := semisimple)
      (hSemisimpleOrder := hSemisimpleOrder)
      (t0 := ⟨t, htLevi⟩) (ht := ht) (hFt := hFt)
      (connected := connected) (hconnected := hconnected) (hLevi := hLevi)
      (hCentralizerCriterion := hCentralizerCriterion)
  have hSemisimple : OriginalBDRDesignatedSourceR57.PrimeToPSemisimple p dualParameter :=
    hCentralizerPair.1
  have hCentralizer : OriginalBDRDesignatedSourceR57.FullCentralizerInLevi
      B0star dualParameter := hCentralizerPair.2
  have hStarBack : starTo dualParameter = sCycle := by
    apply Subtype.ext
    exact parameterData.property

  have hFirstParameter : piStar dualParameter = sFactor := by
    change factorCast.symm (cycleFixed.symm (starTo dualParameter)) = sFactor
    rw [hStarBack]
    simp only [sCycle, MulEquiv.symm_apply_apply]
  trace "FEIT_HRADICAL_BOUNDARY 111B_AFTER_ORIGINAL_FULL_CENTRALIZER"

  let Q0m := EvenDOriginalProductQuotientsR58.radicalQuotient Aconst Q0
  trace "FEIT_HRADICAL_BOUNDARY 111B1_AFTER_Q0"
  let W0m := EvenDOriginalProductQuotientsR58.intersectionQuotient Aconst Dm.j W0
  trace "FEIT_HRADICAL_BOUNDARY 111B2_AFTER_W0"
  let Q1m := EvenDOriginalProductQuotientsR58.radicalQuotient Avary skew.QG
  trace "FEIT_HRADICAL_BOUNDARY 111B3_AFTER_Q1"
  let W1m := EvenDOriginalProductQuotientsR58.intersectionQuotient Avary
    (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (skew.r + 1))
      (fun _ => skew.G) (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
      (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0))
    skew.P
  trace "FEIT_HRADICAL_BOUNDARY 111B4_AFTER_W1"

  -- The two guarded fixed-model dimension clauses are context inputs, not
  -- dimension witnesses. Produce nonemptiness from the SAME existing P and Q.
  have hNonemptyY0 : Nonempty (Published.variety B0 Q0m).obj.left :=
    publishedModelNonempty hBackground hDescent hOrbit
      B0 Q0m R0raw W0m Published hConstruction
  trace "FEIT_HRADICAL_BOUNDARY 111B9_AFTER_NONEMPTY0"
  have hY0ft := (Published.variety B0 Q0m).locallyOfFiniteType
  have hY0qc := (Published.variety B0 Q0m).quasiCompact
  trace "FEIT_HRADICAL_BOUNDARY 111B10_BEFORE_DIMENSION0"
  obtain ⟨dim0, hDim0⟩ := hNatDimension0 Q0m hY0ft hY0qc hNonemptyY0
  trace "FEIT_HRADICAL_BOUNDARY 111C_AFTER_CONSTANT_DIMENSION"

  have hNonemptyY1 : Nonempty (Published.variety B1 Q1m).obj.left :=
    publishedModelNonempty hBackground hDescent hOrbit
      B1 Q1m skew.RG W1m Published hConstruction
  have hY1ft := (Published.variety B1 Q1m).locallyOfFiniteType
  have hY1qc := (Published.variety B1 Q1m).quasiCompact
  obtain ⟨dim1, hDim1⟩ := hNatDimension1 Q1m hY1ft hY1qc hNonemptyY1
  trace "FEIT_HRADICAL_BOUNDARY 112_AFTER_PARAMETERS_QUOTIENTS_DIMENSIONS"

  let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
  let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
  let s1raw := HomogeneousLangProductTranslationDataR8.sourceRestriction
    k (Fin (skew.r + 1)) skew.H skew.cH
  let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
    k skew.r skew.H skew.J0 skew.cH skew.c0
  let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
    k (Fin (skew.r + 1))
    (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
  let hs1raw := HomogeneousLangProductTranslationDataR8.source_normalizes
    k (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i b1raw skew.cH
    (HomogeneousSkewLangTranslationR8.component_normalizes
      k skew.r skew.G skew.H skew.i skew.psi skew.b skew.cH skew.hcH)
  let ht1raw := HomogeneousLangProductTranslationDataR8.target_normalizes
    k (Fin (skew.r + 1)) (fun _ => skew.G)
    (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
    (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0)
    b1raw t1component
    (HomogeneousSkewLangTranslationR8.target_normalizes
      k skew.r skew.G skew.H skew.J0 skew.i skew.j0 skew.psi skew.b
      skew.cH skew.c0 skew.hcH skew.hc0)

  -- Both models use the same literal product Levi inclusion. This is the public
  -- projection consequence of A.factorM, not access to ProductModels' private lemma.
  let lowerProductIncl :=
    HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
      (fun _ => G) (fun _ => D.group x) (fun _ => D.inclusion x)
  have hLeviFactor0 : B0.iM ≫ B0.iP = lowerProductIncl :=
    EvenDOriginalProductQuotientsR58.product_levi_factor Aconst
  have hLeviFactor1 : B1.iM ≫ B1.iP = lowerProductIncl :=
    EvenDOriginalProductQuotientsR58.product_levi_factor Avary

  -- The varying lower tuple square is applied in hLower1 below.

  -- Bind the SAME chosen-scheme point once before introducing lower coordinates.
  have hUpper0point (n : Nm) :
      (TrialityOriginalGeometricCoordinatesR58.upperEquiv (hroot := hroot) d n).val =
        Dm.point n := by
    exact TrialityOriginalGeometricCoordinatesR58.upper_val (hroot := hroot) d n
  trace "FEIT_HRADICAL_BOUNDARY 113E_AFTER_UPPER_POINT_VALUE"

  have hLower0 (l : Nm.subgroupOf Hm) :
      EvenDOriginalBDRNormalTraceR57.lowerPoint B0 (eL0 l) = b0raw l := by
    refine (modelLowerPointFactor B0 lowerProductIncl hLeviFactor0 (eL0 l)
      (eL0 l).val rfl).trans ?_
    trace "FEIT_HRADICAL_BOUNDARY 113A_AFTER_LOWER_POINT_FACTOR0"
    let nl : Nm := ⟨l.val.val, l.property⟩
    have hu :
        (TrialityOriginalGeometricCoordinatesR58.upperEquiv (hroot := hroot) d nl).val =
          b0raw l :=
      (hUpper0point nl).trans (lowerPointValue Nm Hm Dm l).symm
    trace "FEIT_HRADICAL_BOUNDARY 113F_AFTER_LOWER_POINT_VALUE"
    have hLowerSquare := originalLowerUpperTupleSquare
      (K := K) (k := k) (G := G) (L := D.group x) (i := D.inclusion x)
      (hroot := hroot) d hrestrict l
    trace "FEIT_HRADICAL_BOUNDARY 113G_AFTER_RAW_LOWER_VALUE"
    trace "FEIT_HRADICAL_BOUNDARY 113H_AFTER_RAW_LOWER_TUPLE"
    exact hLowerSquare.trans hu

  trace "FEIT_HRADICAL_BOUNDARY 113B_AFTER_LOWER0"
  have hLower1 (l : Nm.subgroupOf Hm) :
      EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eL1 l) = b1raw l := by
    refine (modelLowerPointFactor B1 lowerProductIncl hLeviFactor1 (eL1 l)
      (eL1 l).val rfl).trans ?_
    trace "FEIT_HRADICAL_BOUNDARY 113C_AFTER_LOWER_POINT_FACTOR1"
    have hVia := originalLowerTupleVia
      (K := K) (k := k) (G := G) (L := D.group x) (i := D.inclusion x)
      (hroot := hroot) d hrestrict (iM ≫ iP) hLeviSquare l
    trace "FEIT_HRADICAL_BOUNDARY 113_AFTER_LOWER_TUPLE_INCLUSION"
    exact hVia
  trace "FEIT_HRADICAL_BOUNDARY 113D_AFTER_LOWER1"
  let cU0 := fun z : fixedPoints k B0.sigmaM => s0raw (eL0.symm z)
  let cJ0 := fun z : fixedPoints k B0.sigmaM => t0raw (eL0.symm z)
  let cU1 := fun z : fixedPoints k B1.sigmaM => s1raw (eL1.symm z)
  let cJ1 := fun z : fixedPoints k B1.sigmaM => t1raw (eL1.symm z)
  have hcU0 (z : fixedPoints k B0.sigmaM) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := B0.iU ≫ B0.iP)
        (EvenDOriginalBDRNormalTraceR57.lowerPoint B0 z) (cU0 z).hom := by
    exact normalizesReindex eL0.toEquiv Dm.i (B0.iU ≫ B0.iP)
      (EvenDOriginalProductQuotientsR58.product_radical_factor Aconst)
      b0raw (EvenDOriginalBDRNormalTraceR57.lowerPoint B0) s0raw hLower0 hs0raw z
  run_tac do
    let hbCtx ← readThe Lean.Core.Context
    let hbNow ← IO.getNumHeartbeats
    let used := hbNow - hbCtx.initHeartbeats
    let remaining := hbCtx.maxHeartbeats - used
    liftM (m := IO) do
      let ms ← IO.monoMsNow
      IO.eprintln s!"FEIT_HRADICAL_COST AFTER_HCU0 raw_used={used} raw_max={hbCtx.maxHeartbeats} raw_remaining={remaining} mono_ms={ms}"
      (← IO.getStderr).flush
  have hcJ0 (z : fixedPoints k B0.sigmaM) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := B0.j)
        (EvenDOriginalBDRNormalTraceR57.lowerPoint B0 z) (cJ0 z).hom := by
    exact normalizesReindex eL0.toEquiv B0.j B0.j rfl
      b0raw (EvenDOriginalBDRNormalTraceR57.lowerPoint B0) t0raw hLower0 ht0raw z
  run_tac do
    let hbCtx ← readThe Lean.Core.Context
    let hbNow ← IO.getNumHeartbeats
    let used := hbNow - hbCtx.initHeartbeats
    let remaining := hbCtx.maxHeartbeats - used
    liftM (m := IO) do
      let ms ← IO.monoMsNow
      IO.eprintln s!"FEIT_HRADICAL_COST AFTER_HCJ0 raw_used={used} raw_max={hbCtx.maxHeartbeats} raw_remaining={remaining} mono_ms={ms}"
      (← IO.getStderr).flush
  have hcU1 (z : fixedPoints k B1.sigmaM) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := B1.iU ≫ B1.iP)
        (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z) (cU1 z).hom := by
    exact normalizesReindex eL1.toEquiv
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (skew.r + 1))
        (fun _ => skew.G) skew.H skew.i) (B1.iU ≫ B1.iP)
      (EvenDOriginalProductQuotientsR58.product_radical_factor Avary)
      b1raw (EvenDOriginalBDRNormalTraceR57.lowerPoint B1) s1raw hLower1 hs1raw z
  run_tac do
    let hbCtx ← readThe Lean.Core.Context
    let hbNow ← IO.getNumHeartbeats
    let used := hbNow - hbCtx.initHeartbeats
    let remaining := hbCtx.maxHeartbeats - used
    liftM (m := IO) do
      let ms ← IO.monoMsNow
      IO.eprintln s!"FEIT_HRADICAL_COST AFTER_HCU1 raw_used={used} raw_max={hbCtx.maxHeartbeats} raw_remaining={remaining} mono_ms={ms}"
      (← IO.getStderr).flush
  have hcJ1 (z : fixedPoints k B1.sigmaM) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := B1.j)
        (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z) (cJ1 z).hom := by
    exact normalizesReindex eL1.toEquiv B1.j B1.j rfl
      b1raw (EvenDOriginalBDRNormalTraceR57.lowerPoint B1) t1raw hLower1 ht1raw z
  run_tac do
    let hbCtx ← readThe Lean.Core.Context
    let hbNow ← IO.getNumHeartbeats
    let used := hbNow - hbCtx.initHeartbeats
    let remaining := hbCtx.maxHeartbeats - used
    liftM (m := IO) do
      let ms ← IO.monoMsNow
      IO.eprintln s!"FEIT_HRADICAL_COST AFTER_HCJ1 raw_used={used} raw_max={hbCtx.maxHeartbeats} raw_remaining={remaining} mono_ms={ms}"
      (← IO.getStderr).flush

  -- The regularity conjunctions refer to the literal B0/B1 raw loci below,
  -- after the SAME Q/P casts. They are not additional structural assumptions.
  let X0 := HomogeneousLangFiberR8.locus k Q0m R0raw B0.sigma B0.step
    B0.imageFactorization.symm
    (HomogeneousQuotientIntersectionMapR8.orbit k (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m)
  let X1 := HomogeneousLangFiberR8.locus k Q1m skew.RG B1.sigma B1.step
    B1.imageFactorization.symm
    (HomogeneousQuotientIntersectionMapR8.orbit k (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m)
  have hF0trace : B0.sigma = Dm.F := by
    change HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (m - 1 + 1))
      (fun _ => G) (fun _ => G)
      (HomogeneousQuotientSkewWordR8.predecessor (m - 1))
      (HomogeneousQuotientSkewWordR8.ambientStep k (m - 1) G (Iso.refl G) psiD) =
      SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G) psiD (m - 1 + 1)
    exact HomogeneousQuotientSkewWordR8.groupMap_eq_skew
      k (m - 1) G (Iso.refl G) psiD
  have hS0trace : B0.step = Dm.step := by
    change qImage = Dm.step
    exact hStep0.symm
  -- Prepare the SAME raw Q0/R0raw/W0 locus once, before its model transport.
  -- The small helper discharges both the square and dependent regularity casts.
  obtain ⟨hSquare0trace, hft0trace, hqc0trace, hd0trace⟩ :=
    rawRegularityPresentation k Dm.i Dm.j Q0 R0raw W0
      Dm.F B0.sigma Dm.step B0.step hF0trace hS0trace
      Dm.step_square hft0raw hqc0raw hd0raw
  have hReg0 : LocallyOfFiniteType X0.hom ∧ QuasiCompact X0.hom ∧
      IsClosedImmersion (pullback.diagonal X0.hom) := by
    have h := EvenDOriginalProductRegularityR58.regularity Aconst Dm.j
      Q0 R0raw W0 B0.sigma B0.step hSquare0trace hft0trace hqc0trace hd0trace
    -- Both sides use the same radicalQuotient/intersectionQuotient. The only
    -- differing square certificates are proof-irrelevant; model projections
    -- reduce without naming the private assembleModel declaration.
    change LocallyOfFiniteType X0.hom ∧ QuasiCompact X0.hom ∧
      IsClosedImmersion (pullback.diagonal X0.hom) at h
    exact h
  run_tac do
    let hbCtx ← readThe Lean.Core.Context
    let hbNow ← IO.getNumHeartbeats
    let used := hbNow - hbCtx.initHeartbeats
    let remaining := hbCtx.maxHeartbeats - used
    liftM (m := IO) do
      let ms ← IO.monoMsNow
      IO.eprintln s!"FEIT_HRADICAL_COST AFTER_HREG0 raw_used={used} raw_max={hbCtx.maxHeartbeats} raw_remaining={remaining} mono_ms={ms}"
      (← IO.getStderr).flush

  have hReg1 : LocallyOfFiniteType X1.hom ∧ QuasiCompact X1.hom ∧
      IsClosedImmersion (pullback.diagonal X1.hom) := by
    let eN := TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
      a0 E d.data.upper
    let eL := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
      a0 H E d.data.upper d.data.upper_mem d.data.lower
    let I := EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
      Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU eN eL
    have h := varyingInputRegularity k Dd (m - 1) F hpower I Avary
    -- The SAME native input is the input of the retained public skew producer.
    -- Its modelLocus-to-X1 conversion remains explicit, including Q/P casts.
    change LocallyOfFiniteType X1.hom ∧ QuasiCompact X1.hom ∧
      IsClosedImmersion (pullback.diagonal X1.hom) at h
    exact h
  run_tac do
    let hbCtx ← readThe Lean.Core.Context
    let hbNow ← IO.getNumHeartbeats
    let used := hbNow - hbCtx.initHeartbeats
    let remaining := hbCtx.maxHeartbeats - used
    liftM (m := IO) do
      let ms ← IO.monoMsNow
      IO.eprintln s!"FEIT_HRADICAL_COST AFTER_HREG1 raw_used={used} raw_max={hbCtx.maxHeartbeats} raw_remaining={remaining} mono_ms={ms}"
      (← IO.getStderr).flush
  trace "FEIT_HRADICAL_BOUNDARY 113_AFTER_POINT_NORMALIZATION_AND_MODEL_REGULARITY"
  let Y0 := EvenDOriginalBDRNormalTraceR57.modelGeometry
    B0 Q0m R0raw W0m hReg0.1 hReg0.2.1 hReg0.2.2
  let Y1 := EvenDOriginalBDRNormalTraceR57.modelGeometry
    B1 Q1m skew.RG W1m hReg1.1 hReg1.2.1 hReg1.2.2
  let rho0 := EvenDOriginalBDRNormalTraceR57.modelAction B0 Q0m R0raw W0m cU0 cJ0 hcU0 hcJ0
  let rho1 := EvenDOriginalBDRNormalTraceR57.modelAction B1 Q1m skew.RG W1m cU1 cJ1 hcU1 hcJ1
  let trOld0 := eulerTrace C (TrialityOriginalPrimarySchemeSourceR50.geometry Nm Hm Dm) ell
    (TrialityOriginalNormalDLR50.originalTranslation Nm Hm Dm)
  let trOld1 := eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source ell
    (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction
  let tr0 := eulerTrace C Y0 ell rho0
  let tr1 := eulerTrace C Y1 ell rho1

  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_HRADICAL_POSTREG AFTER_TRACE_CONTEXT"
      (← IO.getStderr).flush
  -- Expose only public literal records. ProductTrace's private names never occur.
  have ha0trace (n : Nm) : a0raw n ≫ B0.sigma.hom.hom = a0raw n := by
    exact fixedPointOfGroupEndEq k (G := Dm.G) hF0trace (a0raw n) (ha0raw n)
  have hb0trace (l : Nm.subgroupOf Hm) : b0raw l ≫ B0.sigma.hom.hom = b0raw l := by
    exact fixedPointOfGroupEndEq k (G := Dm.G) hF0trace (b0raw l) (hb0raw l)
  have hFactor0trace : B0.iU ≫ B0.iP = Dm.i :=
    EvenDOriginalProductQuotientsR58.product_radical_factor Aconst
  have hs0model (l : Nm.subgroupOf Hm) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := B0.iU ≫ B0.iP)
        (b0raw l) (s0raw l).hom := by
    exact normalizesOfInclusionEq (k := k) Dm.i (B0.iU ≫ B0.iP) hFactor0trace
      (b0raw l) (s0raw l).hom (hs0raw l)
  let rawGeometry0 : Geometry k := {
    obj := HomogeneousLangFiberR8.locus k Q0 R0raw B0.sigma B0.step hSquare0trace O0,
    locallyOfFiniteType := hft0trace, quasiCompact := hqc0trace, closedDiagonal := hd0trace }
  let rawAction0 : (Nm × Nm.subgroupOf Hm) →* Aut rawGeometry0.obj :=
    HomogeneousLangTranslationActionR8.action k Dm.i Dm.j Q0 R0raw W0 O0
      (HomogeneousQuotientIntersectionMapR8.orbit_square k Dm.i Dm.j Q0 R0raw W0)
      B0.sigma B0.step hSquare0trace
      a0raw b0raw s0raw t0raw hs0raw ht0raw ha0trace hb0trace
  let modelActionRaw0 : (Nm × Nm.subgroupOf Hm) →* Aut Y0.obj :=
    HomogeneousLangTranslationActionR8.action k (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m
      (HomogeneousQuotientIntersectionMapR8.orbit k
        (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m)
      (HomogeneousQuotientIntersectionMapR8.orbit_square k
        (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m)
      B0.sigma B0.step B0.imageFactorization.symm
      a0raw b0raw s0raw t0raw hs0model ht0raw ha0trace hb0trace
  have hProduct0 :
      eulerTrace C Y0 ell modelActionRaw0 =
        eulerTrace C rawGeometry0 ell rawAction0 := by
    exact EvenDOriginalProductTraceR58.euler_trace Aconst Dm.j
      Q0 R0raw W0 B0.sigma B0.step hSquare0trace hft0trace hqc0trace hd0trace
      a0raw b0raw s0raw t0raw hs0raw ht0raw ha0trace hb0trace hp C hSupport hIso ell
  have hRawOld0 : eulerTrace C rawGeometry0 ell rawAction0 = trOld0 := by
    exact TrialityOriginalRawTracePresentationR63.original_raw_trace
      k Nm Hm Dm B0.sigma B0.step O0 hF0trace hS0trace hOrbit0.symm
      hSquare0trace
      (HomogeneousQuotientIntersectionMapR8.orbit_square k Dm.i Dm.j Q0 R0raw W0)
      hft0trace hqc0trace hd0trace ha0trace hb0trace C ell
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_HRADICAL_POSTREG AFTER_CONSTANT_PRODUCT_AND_RAW_IDENTIFICATION"
      (← IO.getStderr).flush
  have hUpper0trace (n : Nm) : (eN0 n).val = a0raw n := by
    exact hUpper0point n
  have hAction0trace :
      modelActionRaw0 = rho0.comp (eN0.prodCongr eL0).toMonoidHom := by
    apply MonoidHom.ext
    rintro ⟨n,l⟩
    change modelActionRaw0 (n,l) = rho0 (eN0 n,eL0 l)
    exact translationActionAt k (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m
      (HomogeneousQuotientIntersectionMapR8.orbit k
        (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m)
      (HomogeneousQuotientIntersectionMapR8.orbit_square k
        (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m)
      B0.sigma B0.step B0.imageFactorization.symm
      a0raw b0raw s0raw t0raw hs0model ht0raw ha0trace hb0trace
      (GroupSchemeFixedPointActionR8.inclusion k B0.sigma)
      (EvenDOriginalBDRNormalTraceR57.lowerPoint B0)
      cU0 cJ0 hcU0 hcJ0
      (GroupSchemeFixedPointActionR8.inclusion_fixed k B0.sigma)
      (EvenDOriginalBDRNormalTraceR57.lowerPoint_fixed B0)
      n l (eN0 n) (eL0 l) (hUpper0trace n).symm (hLower0 l).symm
  have hTrace0 (n : Nm) (l : Nm.subgroupOf Hm) :
      trOld0 (n,l) = tr0 (eN0 n,eL0 l) := by
    calc
      trOld0 (n,l) = eulerTrace C rawGeometry0 ell rawAction0 (n,l) :=
        (congrFun hRawOld0 (n,l)).symm
      _ = eulerTrace C Y0 ell modelActionRaw0 (n,l) :=
        (congrFun hProduct0 (n,l)).symm
      _ = tr0 (eN0 n,eL0 l) := by
        rw [hAction0trace]
        rfl

  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_HRADICAL_POSTREG AFTER_CONSTANT_TRACE"
      (← IO.getStderr).flush
  trace "FEIT_HRADICAL_BOUNDARY 114_AFTER_CONSTANT_TRACE"
  -- Varying side: the original comparison source is already this literal raw
  -- locus/action. B1's groupMap, subgroupStep and target inclusion are the same.
  let iRaw1trace := HomogeneousQuotientFiniteProductR8.inclusion k
    (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i
  have hFactor1trace : B1.iU ≫ B1.iP = iRaw1trace :=
    EvenDOriginalProductQuotientsR58.product_radical_factor Avary
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 01_AFTER_FACTOR"
  have hSquare1trace : iRaw1trace ≫ B1.sigma = B1.step ≫ B1.j :=
    (congrArg (fun i => i ≫ B1.sigma) hFactor1trace).symm.trans B1.imageFactorization.symm
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 02_AFTER_IMAGE_SQUARE"
  have ha1trace (n : Nm) : a1raw n ≫ B1.sigma.hom.hom = a1raw n := by
    exact HomogeneousSkewLangTranslationR8.pointTuple_fixed
      k skew.r skew.G skew.psi skew.sigma skew.F skew.hpower (skew.a n) (skew.ha n)
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 03_AFTER_UPPER_FIXED"
  have hb1trace (l : Nm.subgroupOf Hm) : b1raw l ≫ B1.sigma.hom.hom = b1raw l := by
    exact HomogeneousSkewLangTranslationR8.pointTuple_fixed
      k skew.r skew.G skew.psi skew.sigma skew.F skew.hpower (skew.b l) (skew.hb l)
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 04_AFTER_LOWER_FIXED"
  have hs1model (l : Nm.subgroupOf Hm) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := B1.iU ≫ B1.iP)
        (b1raw l) (s1raw l).hom := by
    exact normalizesOfInclusionEq (k := k) iRaw1trace (B1.iU ≫ B1.iP) hFactor1trace
      (b1raw l) (s1raw l).hom (hs1raw l)
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 05_AFTER_MODEL_NORMALIZER"
  let modelActionRaw1 : (Nm × Nm.subgroupOf Hm) →* Aut Y1.obj :=
    TrialityVaryingRawActionR63.rawAction K k Dd (m - 1) F hpower
      hQuotient hProduct Ed cU hcU
      (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower)
      (D.inclusion x) psiL hrestrict hpowerL Avary hProdReductive
      hVaryParabolic hProdLevi hVaryComplete hVaryRadical hProdPositive
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 10_AFTER_RAW_ACTION"
  have hProduct1 : eulerTrace C Y1 ell modelActionRaw1 = trOld1 := by
    exact TrialityVaryingRawTraceR63.euler_trace K k Dd (m - 1) F hpower
      hQuotient hProduct Ed cU hcU
      (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower)
      (D.inclusion x) psiL hrestrict hpowerL Avary hProdReductive
      hVaryParabolic hProdLevi hVaryComplete hVaryRadical hProdPositive
      hp C hSupport hIso ell
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 20_AFTER_PRODUCT_TRACE"
  have hUpper1trace (n : Nm) : (eN1 n).val = a1raw n := by
    rfl
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 30_AFTER_UPPER_POINT"
  have hAction1trace :
      modelActionRaw1 = rho1.comp (eN1.prodCongr eL1).toMonoidHom := by
    have hAction1Inferred := TrialityVaryingActionReindexR63.action_reindex K k Dd (m - 1) F hpower
      hQuotient hProduct Ed cU hcU
      (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower)
      (D.inclusion x) psiL hrestrict hpowerL Avary hProdReductive
      hVaryParabolic hProdLevi hVaryComplete hVaryRadical hProdPositive
      eN1 eL1 hUpper1trace hLower1
    exact hAction1Inferred
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 40_AFTER_ACTION_REINDEX"
  have hTrace1 (n : Nm) (l : Nm.subgroupOf Hm) :
      trOld1 (n,l) = tr1 (eN1 n,eL1 l) := by
    calc
      trOld1 (n,l) = eulerTrace C Y1 ell modelActionRaw1 (n,l) :=
        (congrFun hProduct1 (n,l)).symm
      _ = tr1 (eN1 n,eL1 l) := by
        rw [hAction1trace]
        rfl
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 50_AFTER_TRACE_REINDEX"
  -- hDictPrimal is the precise structural binding of the original dual
  -- dictionary's primal field to this derived same-model commonParabolics.
  have hCommonN (n : Nm) :
      dict.primal.upperFixed.symm (eN0 n) = eN1 n := by
    rw [hDictPrimal]
    rfl
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 60_AFTER_COMMON_UPPER"
  have hCommonL (l : Nm.subgroupOf Hm) :
      dict.primal.lowerFixed.symm (eL0 l) = eL1 l := by
    rw [hDictPrimal]
    rfl
  hRadicalStageR63 "FEIT_HRADICAL_VARYING 70_AFTER_COMMON_LOWER"
  let tr1pull := fun z => tr1 (dict.primal.upperFixed.symm z.1, dict.primal.lowerFixed.symm z.2)
  have hTrace1pull (n : Nm) (l : Nm.subgroupOf Hm) :
      trOld1 (n,l) = tr1pull (eN0 n,eL0 l) := by
    simpa only [tr1pull, hCommonN, hCommonL] using hTrace1 n l

  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_HRADICAL_POSTREG AFTER_VARYING_TRACE_AND_COMMON"
      (← IO.getStderr).flush
  let hNormalComparison := hNormalComparisonDomain dualParameter Q0m Q1m

  trace "FEIT_HRADICAL_BOUNDARY 120_BEFORE_LOCAL_RADICAL_PROOF"
  have hRadical :
      ∀ beta ∈ TrialityOriginalCoprimeSourceR50.coprimeSeries
        a0 H E d.data.upper d.data.upper_mem d.data.lower (series t),
      ∃ shift : ℕ, FiniteBimoduleContractionR8.contract trOld0 (beta : _ → ℂ) =
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract trOld1 (beta : _ → ℂ) n := by
    intro beta hbeta
    let beta0 := VirtualFiberProduct.pullbackIrr eL0.symm beta
    have hbeta0 : OriginalBDRActualTorusDataR57.rationalSeries Published
        unitCoordinates p rootsID dict.roots.delta dict.tori dualParameter beta0 := by
      let theta0 : Irr (fixedPoints k FL) :=
        TrialityOriginalCoprimeSourceR50.originalLabel
          a0 H E d.data.upper d.data.upper_mem d.data.lower beta
      have hTheta0 : VirtualFiberProduct.pullbackIrr qL.symm beta = theta0 :=
        Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label
          (S := fixedPoints k F) (L := fixedPoints k FL)
          a0 H E d.data.upper d.data.upper_mem d.data.lower beta
      have hBeta0 : beta0 = VirtualFiberProduct.pullbackIrr piL theta0 := by
        rw [← hTheta0]
        apply Irr.ext
        intro z
        simp only [beta0, VirtualFiberProduct.pullbackIrr_apply, piL,
          MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      have hThetaOriginal : theta0 ∈ series t := hbeta
      have hThetaFactor : theta0 ∈
          OriginalBDRActualTorusDataR57.rationalSeries Published unitCoordinates
            p rootsID factorDelta factorTori sFactor := by
        have hSeriesAt := hOriginalSeries sFactor
        rw [hFactorParameter] at hSeriesAt
        exact hSeriesAt ▸ hThetaOriginal
      have hThetaProjected : theta0 ∈
          OriginalBDRActualTorusDataR57.rationalSeries Published unitCoordinates
            p rootsID factorDelta factorTori (piStar dualParameter) := by
        rw [hFirstParameter]
        exact hThetaFactor
      have hProduct := (hTaylor88 dualParameter hSemisimple theta0).mp hThetaProjected
      simpa only [← hBeta0] using hProduct
    have hb : (beta : Nm.subgroupOf Hm → ℂ) =
        fun l => beta0 (eL0 l) := by
      funext l
      simp only [beta0, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
    have hBDR := EvenDOriginalBDRContractionR58.raw_normal_contraction (F := K) (K := k)
      B0 B1 B0star B1star Q0m R0raw W0m Q1m skew.RG W1m
      cU0 cJ0 hcU0 hcJ0 cU1 cJ1 hcU1 hcJ1
      hReg0.1 hReg0.2.1 hReg0.2.2 hReg1.1 hReg1.2.1 hReg1.2.2
      hBackground hDescent hOrbit Published hConstruction hp C hSupport hIso
      hPublishedOrdinary unitCoordinates rootsID Tbase TbaseStar iTbase iTbaseStar
      RootIndex DualRootIndex dict dualParameter hSemisimple hCentralizer
      hNormalComparison ell dim0 dim1 hDim0 hDim1 beta0 hbeta0
    refine ⟨dim0 + dim1, ?_⟩
    funext n
    have h0 := FiniteBimoduleContractionEquivalenceR8.of_trace_equiv
      eN0 eL0 trOld0 tr0 hTrace0 (beta0 : _ → ℂ) n
    have h1 := FiniteBimoduleContractionEquivalenceR8.of_trace_equiv
      eN0 eL0 trOld1 tr1pull hTrace1pull (beta0 : _ → ℂ) n
    rw [← hb] at h0 h1
    exact h0.trans ((congrFun hBDR (eN0 n)).trans
      (congrArg (fun z : ℂ => (-1 : ℂ)^(dim0 + dim1) * z) h1.symm))

  exact TrialityOriginalOrdinaryConclusionR58.original_selected_ordinary_coprime
    K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL
    hFL hcomm hupper FD series dualOperator hcov hrational t y0 tauL hrep hsquare
    hTauDominant hLeviReduced z hz hdual hinner q hq iDual Lstar qstar hqstar
    quotientDual hfaithful hcentral htransport hpartition
    U iU hiU hGft hGqc hGaff hAffineImage hQuotient hProduct hBackground hDescent
    P0 iP iUP iM hUFactor hLeviSquare hReductive hParabolicVariety hLeviVariety
    hClosedP hClosedM hComplete hParabolicRadical leviProduct hLeviProduct
    Published hConstruction haorder
    dualLevi semisimple upperSeries hDL hGalois ht hFt connected hconnected hLevi
    chi hmember hR phi period recognition hsub (p := p)
    qSize rootCount hqSize hrootCount hS hL
    hLeviNormalizes hPred V j hj qImage hImageSquare hImageInjective hOrbit
    C ell hp hInt hSupport hIso hPublishedOrdinary hRadical hBrauer

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_HRADICAL_BOUNDARY 130_AFTER_PUBLIC_COMMAND"
    (← IO.getStderr).flush

end Feit.TrialityOriginalHRadicalConclusionR58
