import Mathlib.Init
import Feit.TrialityVaryingRawActionR63
import Feit.TrialityVaryingCertificatesR63

/-! Reindex the SAME constructed raw varying action by the original coordinates.
The only additional inputs are the existing upper/lower coordinate equivalences
and their point identities. The model action and normalization witnesses are
constructed here; no action equality or original conclusion is supplied. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option pp.maxSteps 1000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 8
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityVaryingActionReindexR63
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open AlgebraicHomogeneousQuotientStatementR8 GeneralReductiveDLSourceR57
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private theorem normalizesPointReindex
    {k : Type} [Field k]
    {G U : Grp (Over (Spec (CommRingCat.of k)))}
    (i : U ⟶ G) {L M : Type} (e : L ≃ M)
    (b : L → (base k ⟶ G.X)) (b' : M → (base k ⟶ G.X))
    (s : L → Aut U) (hPoint : ∀ l, b' (e l) = b l)
    (hs : ∀ l, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (b l) (s l).hom) (z : M) :
    HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (b' z) (s (e.symm z)).hom := by
  have hValue : b' z = b (e.symm z) :=
    (congrArg b' (e.apply_symm_apply z)).symm.trans (hPoint (e.symm z))
  exact Eq.mpr (congrArg (fun x : base k ⟶ G.X =>
    HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) x (s (e.symm z)).hom) hValue) (hs (e.symm z))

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

/-- The actual rawAction equals the SAME model action in the supplied original
point coordinates. These coordinate facts are already derived by the caller. -/
theorem action_reindex
    (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k]
    (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r + 1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (E : ParabolicData (F := K) D F hQuotient)
    (cU : fixedPoints k E.sigmaM → Aut D.U)
    (hcU : ∀ l, HomogeneousQuotientTranslationsR8.Normalizes k (i := D.i)
      (EvenDOriginalDLOrdinaryR57.lowerPoint D F hQuotient E l) (cU l).hom)
    {N L : Type} [Group N] [Group L]
    (eN : N ≃* fixedPoints k F) (eL : L ≃* fixedPoints k E.sigmaM)
    (ell : E.M ⟶ D.G) (psiM : End E.M)
    (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (hpowerM : psiM ^ (r + 1) = E.sigmaM)
    (A : EvenDOriginalProductModelsR58.ImageParabolics
      D (Fin (r + 1)) (fun a => a.val) E.M ell)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r + 1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r + 1) => E.M))
    (hComplete : CompleteQuotient
      (EvenDOriginalProductModelsR58.parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r + 1)) A.P
        (fun a : Fin (r + 1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain K k
      (∏ᶜ fun _ : Fin (r + 1) => D.G)
      (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (r + 1))
        (fun _ => D.G) (fun _ => D.G)
        (HomogeneousQuotientSkewWordR8.predecessor r)
        (HomogeneousQuotientSkewWordR8.ambientStep k r D.G (Iso.refl D.G) D.psi))) :
    let I := EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
      D r F hpower hQuotient hProduct E cU hcU eN eL
    let skew := EvenDTrialityVaryingSkewSourceR55.toSkewData I
    let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      D r E.M ell psiM hrestrict F E.sigmaM hpower hpowerM
      E.finiteUpper E.finiteLower A hQuotient hReductive hParabolic hLevi
      hComplete hUnipotentRadical hPositive
    let Q1m := EvenDOriginalProductQuotientsR58.radicalQuotient A skew.QG
    let W1m := EvenDOriginalProductQuotientsR58.intersectionQuotient A
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (skew.r + 1))
        (fun _ => skew.G) (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
        (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0))
      skew.P
    let iRaw1trace := HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i
    let hFactor1trace : B1.iU ≫ B1.iP = iRaw1trace :=
      EvenDOriginalProductQuotientsR58.product_radical_factor A
    let hSquare1trace : iRaw1trace ≫ B1.sigma = B1.step ≫ B1.j :=
      (congrArg (fun i => i ≫ B1.sigma) hFactor1trace).symm.trans B1.imageFactorization.symm
    let hReg1 := EvenDOriginalProductRegularityR58.regularity A B1.j
      skew.QG skew.RG skew.P B1.sigma B1.step hSquare1trace
      skew.hXft skew.hXqc skew.hXd
    let Y1 := EvenDOriginalBDRNormalTraceR57.modelGeometry
      B1 Q1m skew.RG W1m hReg1.1 hReg1.2.1 hReg1.2.2
    let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
    let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
    let s1raw := HomogeneousLangProductTranslationDataR8.sourceRestriction
      k (Fin (skew.r + 1)) skew.H skew.cH
    let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
      k skew.r skew.H skew.J0 skew.cH skew.c0
    let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
      k (Fin (skew.r + 1))
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
    ∀ (eU : N ≃* fixedPoints k B1.sigma)
      (eM : L ≃* fixedPoints k B1.sigmaM)
      (hUpper : ∀ n, (eU n).val = a1raw n)
      (hLower : ∀ l, EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eM l) = b1raw l),
    let cUModel := fun z : fixedPoints k B1.sigmaM => s1raw (eM.symm z)
    let cJModel := fun z : fixedPoints k B1.sigmaM => t1raw (eM.symm z)
    let cert := TrialityVaryingCertificatesR63.certificates K k D r F hpower
      hQuotient hProduct E cU hcU eN eL ell psiM hrestrict hpowerM A
      hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive
    let ht1raw := HomogeneousLangProductTranslationDataR8.target_normalizes
      k (Fin (skew.r + 1)) (fun _ => skew.G)
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
      (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0)
      b1raw t1component
      (HomogeneousSkewLangTranslationR8.target_normalizes
        k skew.r skew.G skew.H skew.J0 skew.i skew.j0 skew.psi skew.b
        skew.cH skew.c0 skew.hcH skew.hc0)
    let hcUModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.iU ≫ B1.iP) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
      (cUModel z).hom :=
      normalizesPointReindex (B1.iU ≫ B1.iP) eM.toEquiv b1raw
        (EvenDOriginalBDRNormalTraceR57.lowerPoint B1) s1raw hLower cert.2.2.2
    let hcJModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.j) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
      (cJModel z).hom :=
      normalizesPointReindex B1.j eM.toEquiv b1raw
        (EvenDOriginalBDRNormalTraceR57.lowerPoint B1) t1raw hLower ht1raw
    (TrialityVaryingRawActionR63.rawAction K k D r F hpower
      hQuotient hProduct E cU hcU eN eL ell psiM hrestrict hpowerM A
      hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive :
      (N × L) →* Aut Y1.obj) =
      (EvenDOriginalBDRNormalTraceR57.modelAction B1 Q1m skew.RG W1m
        cUModel cJModel hcUModel hcJModel).comp (eU.prodCongr eM).toMonoidHom := by
  classical
  intro I skew B1 Q1m W1m iRaw1trace hFactor1trace hSquare1trace hReg1 Y1
    a1raw b1raw s1raw t1component t1raw eU eM hUpper hLower
    cUModel cJModel cert ht1raw hcUModel hcJModel
  apply MonoidHom.ext
  rintro ⟨n,l⟩
  exact translationActionAt k (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m
    (HomogeneousQuotientIntersectionMapR8.orbit k
      (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m)
    (HomogeneousQuotientIntersectionMapR8.orbit_square k
      (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m)
    B1.sigma B1.step B1.imageFactorization.symm
    a1raw b1raw s1raw t1raw cert.2.2.2 ht1raw cert.2.1 cert.2.2.1
    (GroupSchemeFixedPointActionR8.inclusion k B1.sigma)
    (EvenDOriginalBDRNormalTraceR57.lowerPoint B1)
    cUModel cJModel hcUModel hcJModel
    (GroupSchemeFixedPointActionR8.inclusion_fixed k B1.sigma)
    (EvenDOriginalBDRNormalTraceR57.lowerPoint_fixed B1)
    n l (eU n) (eM l) (hUpper n).symm (hLower l).symm

end Feit.TrialityVaryingActionReindexR63
