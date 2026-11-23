import Mathlib.Lean.Elab.Term
import Feit.TrialityVaryingActionReindexR63
import Feit.TrialityOriginalGeometricSourceR57
import Feit.TrialityOriginalRawTracePresentationR63
import Feit.EvenDOriginalProductTraceR58
import Feit.EvenDOriginalBDRNormalTraceR57
import Feit.TrialityOriginalRawCoordinatesR66
import Feit.TrialityOriginalTerminalFModelR58

/-! The constant trace at the SAME original geometric witness and literal
chosenScheme. Exact private-name resolution reuses that retained construction;
no alternative SchemeData or final Source provider is introduced. The two
forward point identities are structural coordinate inputs. Action and Euler
trace equalities are proved here. Common dual coordinates/BDR remain separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalConstantTraceR66

-- Premise retrieval only: all declarations still undergo ordinary kernel checking.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "TrialityOriginalConstantTraceR66"
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47
open TrialityOriginalGeometricPacketR57 TrialityOriginalTerminalFModelR58
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open GeneralReductiveDLSourceR57 ClassicalCompactSupportInterfaceR8
open AlgebraicHomogeneousQuotientStatementR8

-- Exact retained Name.num0, without visibility change or string re-parsing.
local macro "originalChosenSchemePrivate" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.TrialityOriginalGeometricSourceR57
    `Feit.TrialityOriginalGeometricSourceR57.chosenScheme)).raw⟩

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm

private theorem normalizesOfInclusionEq
    {k : Type} [Field k]
    {G U : Grp (Over (Spec (CommRingCat.of k)))}
    (i iModel : U ⟶ G) (hi : iModel = i)
    (b : base k ⟶ G.X) (s : U ⟶ U)
    (h : HomogeneousQuotientTranslationsR8.Normalizes k (i := i) b s) :
    HomogeneousQuotientTranslationsR8.Normalizes k (i := iModel) b s :=
  Eq.mpr (congrArg (fun j : U ⟶ G =>
    HomogeneousQuotientTranslationsR8.Normalizes k (i := j) b s) hi) h

/-- Only re-present the SAME original locus; all three regularity witnesses
come from its existing SchemeData and equality elimination. -/
private theorem originalRegularityPresentation
    (k : Type) [Field k] {A : Type} [Group A]
    (N H : Subgroup A) [N.Normal]
    (D : TrialityOriginalPrimarySchemeSourceR50.SchemeData k N H)
    (F : End D.G) (s : D.U ⟶ D.V)
    (O : D.W.quotient ⟶ D.Q.quotient ⨯ D.R.quotient)
    (hF : F = D.F) (hS : s = D.step) (hO : O = D.orbit)
    (hSquare : D.i ≫ F = s ≫ D.j) :
    LocallyOfFiniteType (HomogeneousLangFiberR8.locus k D.Q D.R F s hSquare O).hom ∧
    QuasiCompact (HomogeneousLangFiberR8.locus k D.Q D.R F s hSquare O).hom ∧
    IsClosedImmersion (pullback.diagonal
      (HomogeneousLangFiberR8.locus k D.Q D.R F s hSquare O).hom) := by
  cases hF
  cases hS
  cases hO
  exact ⟨D.finiteType, D.quasiCompact, D.closedDiagonal⟩

-- Reuse the exact already accepted pointwise translation theorem; the
-- removed local copy was byte-identical to this retained parent source.
local macro "originalTranslationActionAtPrivate" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.TrialityVaryingActionReindexR63
    `Feit.TrialityVaryingActionReindexR63.translationActionAt)).raw⟩

/-- The orbit square determines the orbit on the SAME abstract scheme data. -/
private theorem originalOrbitPresentation_eq
    (k : Type) [Field k] {A : Type} [Group A]
    (N H : Subgroup A) [N.Normal]
    (D : TrialityOriginalPrimarySchemeSourceR50.SchemeData k N H) :
    HomogeneousQuotientIntersectionMapR8.orbit k D.i D.j D.Q D.R D.W = D.orbit := by
  apply HomogeneousQuotientDescentR8.hom_ext k D.W
  exact (HomogeneousQuotientIntersectionMapR8.orbit_square k
    D.i D.j D.Q D.R D.W).trans D.orbit_square.symm

/-- The closed image inclusion determines the step on the SAME abstract data. -/
private theorem originalStepPresentation_eq
    (k : Type) [Field k] {A : Type} [Group A]
    (N H : Subgroup A) [N.Normal]
    (D : TrialityOriginalPrimarySchemeSourceR50.SchemeData k N H)
    (s : D.U ⟶ D.V) (hj : IsClosedImmersion D.j.hom.hom.left)
    (h : s ≫ D.j = D.i ≫ D.F) : s = D.step := by
  letI : IsClosedImmersion D.j.hom.hom.left := hj
  letI : Mono D.j := GroupSchemeImageAutomorphismR8.inclusion_mono k D.j
  apply (cancel_mono D.j).1
  exact h.trans D.step_square

/-- The SAME cohomology spaces and automorphism value give the same scalar trace. -/
private theorem eulerTraceAt_eq
    {k : Type} [Field k] {p : ℕ}
    (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
    {A B : Type} [Group A] [Group B]
    (a : A →* Aut X.obj) (b : B →* Aut X.obj)
    (x : A) (y : B) (h : a x = b y) :
    eulerTrace C X ell a x = eulerTrace C X ell b y := by
  change (∑ i ∈ Finset.range (C.lastDegree X ell + 1),
    (-1 : ℂ)^i * (C.automorphismRepresentation X ell i).character (a x)) =
    (∑ i ∈ Finset.range (C.lastDegree X ell + 1),
    (-1 : ℂ)^i * (C.automorphismRepresentation X ell i).character (b y))
  exact congrArg (fun z : Aut X.obj =>
    ∑ i ∈ Finset.range (C.lastDegree X ell + 1),
      (-1 : ℂ)^i * (C.automorphismRepresentation X ell i).character z) h

section
set_option stderrAsMessages false

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_CONSTANT_TRACE_BEFORE_PUBLIC_COMMAND"
    (← IO.getStderr).flush

set_option cleanup.letToHave false in
/-- Derive the original constant Euler trace at its actual raw coordinates. -/
theorem original_constant_trace
    (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
    (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient)
    (sigma : End D0.G) (tauL : End E0.M) (iLevi : E0.M ⟶ D0.G)
    (hFL : E0.sigmaM ≫ iLevi = iLevi ≫ F)
    (y0 : fixedPoints k F) (m : ℕ) (hroot : sigma ^ m = F)
    (hDomainG : FiniteModelSteinbergR11.Domain K k D0.G sigma)
    [Fintype (fixedPoints k F)] [Finite (fixedPoints k E0.sigmaM)]
    (H : Subgroup (Ambient (fixedAut k D0.G K sigma F
      (commute_of_power k D0.G sigma F m hroot) hDomainG)))
    (theta : Irr (fixedPoints k E0.sigmaM))
    (d : OriginalGeometricData k D0.G E0.M iLevi sigma F E0.sigmaM tauL hFL y0
      (fixedAut k D0.G K sigma F (commute_of_power k D0.G sigma F m hroot) hDomainG)
      H theta m)
    {p : ℕ} [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (ell : CoefficientPrime p)
    (hsquare : tauL ≫ iLevi = iLevi ≫ (innerEnd k D0.G y0.val * sigma))
    (hLeviNormalizes : ∀ l : base k ⟶ E0.M.X,
      ∃ c : Aut D0.U, HomogeneousQuotientTranslationsR8.Normalizes k
        (i := D0.i) (pointMap k iLevi l) c.hom)
    (hPred : IsReduced (CyclicEndomorphismFixedR8.product D0.G (m - 1 + 1)).X.left)
    (V : Grp (Over (Spec (CommRingCat.of k))))
    (j : V ⟶ CyclicEndomorphismFixedR8.product D0.G (m - 1 + 1))
    (hj : IsClosedImmersion j.hom.hom.left)
    (qImage : CyclicEndomorphismFixedR8.product D0.U (m - 1 + 1) ⟶ V)
    (hImageSquare : qImage ≫ j =
      SkewEndomorphismNaturalityR8.productMap D0.i (m - 1 + 1) ≫
        SkewGroupSchemeFixedR8.skewEnd D0.G (1 : Aut D0.G)
          (TrialityOriginalGeometricActionR57.correctedEnd (hroot := hroot) d)
          (m - 1 + 1))
    (hImageInjective : Function.Injective qImage.hom.hom.left.appTop)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k) :
    let a0 := fixedAut k D0.G K sigma F
      (commute_of_power k D0.G sigma F m hroot) hDomainG
    let E : Subgroup (Ambient a0 ⧸ normal a0) := ⊤
    let am := action (normal a0) E d.data.upper
    let bm := lowerAction (normal a0) H E d.data.upper d.data.upper_mem
    let hbm := lowerAction_val (normal a0) H E d.data.upper d.data.upper_mem
    let Nm := EvenDOriginalAmbientFibreR44.normal am
    let Hm := EvenDOriginalAmbientFibreR44.lower am (actualTorus (normal a0) H E) bm hbm
    let psiD := TrialityOriginalGeometricActionR57.correctedEnd (hroot := hroot) d
    let Dd := withEnd D0 psiD
    let psiL := innerEnd k E0.M d.b.val * tauL
    let Dm := originalChosenSchemePrivate d D0.i hsquare
      hLeviNormalizes D0.hi D0.hft D0.hqc D0.haff hPred V j hj qImage
      hImageSquare hImageInjective hQuotient hOrbit
    ∀ (hpower : psiD ^ (m - 1 + 1) = F)
      (hrestrict : psiL ≫ iLevi = iLevi ≫ psiD)
      (hpowerL : psiL ^ (m - 1 + 1) = E0.sigmaM)
      (Aconst : EvenDOriginalProductModelsR58.ImageParabolics
        Dd (Fin (m - 1 + 1)) (fun _ => 0) E0.M iLevi)
      (hProdReductive : Reductive k (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G))
      (hConstParabolic : ConnectedGroupVariety k (∏ᶜ Aconst.P))
      (hProdLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (m - 1 + 1) => E0.M))
      (hConstComplete : CompleteQuotient
        (EvenDOriginalProductModelsR58.parabolicQuotient Aconst hQuotient).quotient)
      (hConstRadical : IsUnipotentRadical
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          Aconst.P (fun _ => Dd.U) Aconst.iU))
      (hProdPositive : FiniteModelSteinbergR11.Domain K k
        (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G)
        (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (m - 1 + 1))
          (fun _ => Dd.G) (fun _ => Dd.G)
          (HomogeneousQuotientSkewWordR8.predecessor (m - 1))
          (HomogeneousQuotientSkewWordR8.ambientStep
            k (m - 1) Dd.G (Iso.refl Dd.G) Dd.psi))),
    let B0 := @EvenDOriginalProductModelsR58.constantProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      Dd (m - 1) E0.M iLevi psiL hrestrict F E0.sigmaM hpower hpowerL
      E0.finiteUpper E0.finiteLower Aconst hQuotient
      hProdReductive hConstParabolic hProdLevi hConstComplete hConstRadical
      hProdPositive V j hj qImage hImageSquare hImageInjective
    let eN0 := TrialityOriginalRawCoordinatesR66.rawUpperEquiv (hroot := hroot) d
    let eL0 := TrialityOriginalRawCoordinatesR66.rawLowerEquiv (hroot := hroot) d
    let a0raw := Dm.point
    let b0raw := TrialityOriginalNormalTranslationR50.lowerPoint Nm Hm Dm
    ∀ (hUpper0trace : ∀ n, (eN0 n).val = a0raw n)
      (hLower0 : ∀ l, EvenDOriginalBDRNormalTraceR57.lowerPoint B0 (eL0 l) = b0raw l),
    let Q0 := Dm.Q
    let R0raw := Dm.R
    let W0 := Dm.W
    let O0 := HomogeneousQuotientIntersectionMapR8.orbit k Dm.i Dm.j Q0 R0raw W0
    let hOrbit0 : O0 = Dm.orbit :=
      originalOrbitPresentation_eq k Nm Hm Dm
    let hF0 : B0.sigma = Dm.F :=
      HomogeneousQuotientSkewWordR8.groupMap_eq_skew
        k (m - 1) D0.G (Iso.refl D0.G) psiD
    let hStep0 : B0.step = Dm.step :=
      originalStepPresentation_eq k Nm Hm Dm B0.step hj hImageSquare
    let hSquare0 : Dm.i ≫ B0.sigma = B0.step ≫ Dm.j :=
      (congrArg (fun f : End Dm.G => Dm.i ≫ f) hF0).trans
        (Dm.step_square.trans (congrArg (fun s : Dm.U ⟶ Dm.V => s ≫ Dm.j) hStep0.symm))
    let hRegRaw := originalRegularityPresentation k Nm Hm Dm
      B0.sigma B0.step O0 hF0 hStep0 hOrbit0 hSquare0
    let Q0m := EvenDOriginalProductQuotientsR58.radicalQuotient Aconst Q0
    let W0m := EvenDOriginalProductQuotientsR58.intersectionQuotient Aconst Dm.j W0
    let hReg0 := EvenDOriginalProductRegularityR58.regularity Aconst Dm.j
      Q0 R0raw W0 B0.sigma B0.step hSquare0 hRegRaw.1 hRegRaw.2.1 hRegRaw.2.2
    let Y0 := EvenDOriginalBDRNormalTraceR57.modelGeometry B0 Q0m R0raw W0m
      hReg0.1 hReg0.2.1 hReg0.2.2
    let s0raw := TrialityOriginalNormalDLR50.radicalOnLower Nm Hm Dm
    let t0raw := TrialityOriginalNormalDLR50.imageOnLower Nm Hm Dm
    let hs0raw := TrialityOriginalNormalDLR50.radical_normalizes Nm Hm Dm
    let ht0raw := TrialityOriginalNormalDLR50.image_normalizes Nm Hm Dm
    let hs0model := fun l => normalizesOfInclusionEq Dm.i (B0.iU ≫ B0.iP)
      (EvenDOriginalProductQuotientsR58.product_radical_factor Aconst)
      (b0raw l) (s0raw l).hom (hs0raw l)
    let cU0 := fun z : fixedPoints k B0.sigmaM => s0raw (eL0.symm z)
    let cJ0 := fun z : fixedPoints k B0.sigmaM => t0raw (eL0.symm z)
    let hcU0 : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B0.iU ≫ B0.iP) (EvenDOriginalBDRNormalTraceR57.lowerPoint B0 z)
      (cU0 z).hom := fun z =>
      Eq.mpr (congrArg (fun point : base k ⟶ B0.G.X =>
        HomogeneousQuotientTranslationsR8.Normalizes k (i := B0.iU ≫ B0.iP)
          point (cU0 z).hom)
        ((congrArg (EvenDOriginalBDRNormalTraceR57.lowerPoint B0)
          (eL0.apply_symm_apply z)).symm.trans (hLower0 (eL0.symm z))))
        (hs0model (eL0.symm z))
    let hcJ0 : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B0.j) (EvenDOriginalBDRNormalTraceR57.lowerPoint B0 z)
      (cJ0 z).hom := fun z =>
      Eq.mpr (congrArg (fun point : base k ⟶ B0.G.X =>
        HomogeneousQuotientTranslationsR8.Normalizes k (i := B0.j)
          point (cJ0 z).hom)
        ((congrArg (EvenDOriginalBDRNormalTraceR57.lowerPoint B0)
          (eL0.apply_symm_apply z)).symm.trans (hLower0 (eL0.symm z))))
        (ht0raw (eL0.symm z))
    let rho0 := EvenDOriginalBDRNormalTraceR57.modelAction B0 Q0m R0raw W0m
      cU0 cJ0 hcU0 hcJ0
    ∀ n l,
      eulerTrace C (TrialityOriginalPrimarySchemeSourceR50.geometry Nm Hm Dm) ell
        (TrialityOriginalNormalDLR50.originalTranslation Nm Hm Dm) (n,l) =
      eulerTrace C Y0 ell rho0 (eN0 n,eL0 l) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_CONSTANT_TRACE_ENTRY"
      (← IO.getStderr).flush
  intro a0 E am bm hbm Nm Hm psiD Dd psiL Dm
    hpower hrestrict hpowerL Aconst hProdReductive hConstParabolic hProdLevi
    hConstComplete hConstRadical hProdPositive B0 eN0 eL0 a0raw b0raw
    hUpper0trace hLower0 Q0 R0raw W0 O0 hOrbit0 hF0 hStep0 hSquare0 hRegRaw
    Q0m W0m hReg0 Y0 s0raw t0raw hs0raw ht0raw hs0model cU0 cJ0 hcU0 hcJ0 rho0 n l
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_CONSTANT_TRACE_AFTER_INTRO"
      (← IO.getStderr).flush
  have ha0trace (n) : a0raw n ≫ B0.sigma.hom.hom = a0raw n :=
    (congrArg (fun f : End Dm.G => a0raw n ≫ f.hom.hom) hF0).trans (Dm.fixed_point n)
  have hb0trace (l) : b0raw l ≫ B0.sigma.hom.hom = b0raw l :=
    (congrArg (fun f : End Dm.G => b0raw l ≫ f.hom.hom) hF0).trans
      (TrialityOriginalNormalTranslationR50.lowerPoint_fixed Nm Hm Dm l)
  let rawGeometry0 : Geometry k := {
    obj := HomogeneousLangFiberR8.locus k Q0 R0raw B0.sigma B0.step hSquare0 O0
    locallyOfFiniteType := hRegRaw.1
    quasiCompact := hRegRaw.2.1
    closedDiagonal := hRegRaw.2.2 }
  let rawAction0 : (Nm × Nm.subgroupOf Hm) →* Aut rawGeometry0.obj :=
    HomogeneousLangTranslationActionR8.action k Dm.i Dm.j Q0 R0raw W0 O0
      (HomogeneousQuotientIntersectionMapR8.orbit_square k Dm.i Dm.j Q0 R0raw W0)
      B0.sigma B0.step hSquare0
      a0raw b0raw s0raw t0raw hs0raw ht0raw ha0trace hb0trace
  let modelActionRaw0 : (Nm × Nm.subgroupOf Hm) →* Aut Y0.obj :=
    HomogeneousLangTranslationActionR8.action k (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m
      (HomogeneousQuotientIntersectionMapR8.orbit k
        (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m)
      (HomogeneousQuotientIntersectionMapR8.orbit_square k
        (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m)
      B0.sigma B0.step B0.imageFactorization.symm
      a0raw b0raw s0raw t0raw hs0model ht0raw ha0trace hb0trace
  have hProduct0 : eulerTrace C Y0 ell modelActionRaw0 (n,l) =
      eulerTrace C rawGeometry0 ell rawAction0 (n,l) :=
    congrFun (EvenDOriginalProductTraceR58.euler_trace Aconst Dm.j
      Q0 R0raw W0 B0.sigma B0.step hSquare0 hRegRaw.1 hRegRaw.2.1 hRegRaw.2.2
      a0raw b0raw s0raw t0raw hs0raw ht0raw ha0trace hb0trace hp C hSupport hIso ell) (n,l)
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_CONSTANT_TRACE_AFTER_PRODUCT_TRACE"
      (← IO.getStderr).flush
  have hRawOld0 : eulerTrace C rawGeometry0 ell rawAction0 (n,l) =
      eulerTrace C (TrialityOriginalPrimarySchemeSourceR50.geometry Nm Hm Dm) ell
        (TrialityOriginalNormalDLR50.originalTranslation Nm Hm Dm) (n,l) :=
    congrFun (TrialityOriginalRawTracePresentationR63.original_raw_trace
      k Nm Hm Dm B0.sigma B0.step O0 hF0 hStep0 hOrbit0 hSquare0
      (HomogeneousQuotientIntersectionMapR8.orbit_square k Dm.i Dm.j Q0 R0raw W0)
      hRegRaw.1 hRegRaw.2.1 hRegRaw.2.2 ha0trace hb0trace C ell) (n,l)
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_CONSTANT_TRACE_AFTER_ORIGINAL_TRACE"
      (← IO.getStderr).flush
  have hAction0 : modelActionRaw0 (n,l) = rho0 (eN0 n,eL0 l) := by
    exact originalTranslationActionAtPrivate k (B0.iU ≫ B0.iP) B0.j Q0m R0raw W0m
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
  calc
    _ = eulerTrace C rawGeometry0 ell rawAction0 (n,l) := hRawOld0.symm
    _ = eulerTrace C Y0 ell modelActionRaw0 (n,l) := hProduct0.symm
    _ = _ := eulerTraceAt_eq C Y0 ell modelActionRaw0 rho0
      (n,l) (eN0 n,eL0 l) hAction0
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_CONSTANT_TRACE_AFTER_FINAL_TRACE"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_CONSTANT_TRACE_AFTER_PUBLIC_COMMAND"
    (← IO.getStderr).flush

end

end Feit.TrialityOriginalConstantTraceR66
