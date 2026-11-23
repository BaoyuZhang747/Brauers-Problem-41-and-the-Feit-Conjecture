import Feit.EvenDOriginalSchemeRawSourceR50
import Feit.EvenDOriginalOperatorGeometryR50
import Feit.EvenDOriginalOneGraphSelectedLeviR48

/-! Same original scheme source feeds the retained original-M operator API.
RawSource is constructed here. Varying geometry and universal ordinary and
normal-radical comparisons remain precise inputs fixed before selection.
The retained theorem selects beta and constructs the full-stabilizer pair.
This joins existing producers; it does not assert a whole even-D family or
reclassify internal norm/correction/properness/actor obligations as sources. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalRawOperatorApplicationR54
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8
open EvenDOriginalAmbientFibreR44 EvenDOriginalFibreRestrictionR43
open EvenDOriginalLeviKernelR45 EvenDOriginalLeviKernelIdentitiesR45
open EvenDOriginalLeviKernelFieldR45 EvenDOriginalFieldQuotientR46
open E6O8OriginalKernelCoordinatesR44
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

variable (k : Type) [Field k] [IsAlgClosed k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {S B X : Type} [Group S] [Finite S] [Group B] [Finite B] [Group X]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)
  (Gamma : Subgroup B) [Gamma.Normal] (chosen : B) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' Gamma chosen) = r + 1)
  (hspan : Gamma ⊔ Subgroup.zpowers chosen = ⊤)
  (l : M) (y : S) (e : S →* X) (he : Function.Injective e)
  (phi : MulAut S) (f : MulAut X)
  (hphi : ∀ v : S, e (phi v) = f (e v))
  (hnorm : CorrectedAutomorphismNormR6.orderedNorm f (e (l : S) * e y) (r + 1) = 1)
  (sigma F : End G) (eta : X →* (base k ⟶ G.X))
  (heta : ∀ x : X, eta (f x) = GroupSchemeFixedPointActionR8.pointEnd k sigma (eta x))
  (hetaInjective : Function.Injective eta)
  (hbase : sigma ^ (r + 1) = F)
  (hfixed : ∀ v : S, GroupSchemeFixedPointActionR8.pointEnd k F (eta (e v)) = eta (e v))
  (hactor : a chosen = MulAut.conj ((l : S) * y) * phi)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
  (graph : Gamma →* Aut G)
  (hpoint : ∀ (g : Gamma) (s : S),
    eta (e s) ≫ (graph g).hom.hom.hom = eta (e (a g.val s)))

local instance ambientFinite : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

local notation "N0" => normal a
local notation "L0" => lower a M b hab
local notation "K0" => kernel a Gamma L0
local notation "points" => eta.comp e
local notation "psi0" => GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma
local notation "Kact" => EvenDOriginalLeviKernelR45.action a M b hab Gamma k G points graph hpoint
local notation "lift0" => fieldLift a M b hab chosen


attribute [local irreducible] GroupSchemeInnerEndR12.innerEnd

variable (hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) = (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) ≫ (graph (conjugationAction Gamma chosen g)).hom)
  (U J : Grp (Over (Spec (CommRingCat.of k)))) (i : U ⟶ G) [Mono i]
  (leviRadical : M → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
    (i := i) ((eta.comp e) m.val) (leviRadical m).hom)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)
  (j : J ⟶ product G (r + 1))
  (hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left)
  [hj : IsClosedImmersion j.hom.hom.left]
  (hft : LocallyOfFiniteType (product G (r + 1)).X.hom)
  (hqc : QuasiCompact (product G (r + 1)).X.hom)
  (haff : IsAffine (product G (r + 1)).X.left)
  (hred : IsReduced (product G (r + 1)).X.left)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1)))
  (T : QuotientData k (product G (r + 1)) J j)
  (step : product U (r + 1) ⟶ J)
  (hstep : productMap i (r + 1) ≫ skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G (eta.comp e) graph hpoint) (powerElement (E6O8OriginalKernelCoordinatesR44.kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab chosen))) (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G (eta.comp e) graph hpoint) (powerElement (E6O8OriginalKernelCoordinatesR44.kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab chosen))) (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
  (p : ℕ) [CharP k p] (hp : p.Prime) (C : PublishedCompactSupport k p)
  (hInt : IntegerTraceInput C) (ell : CoefficientPrime p)

attribute [local irreducible] EvenDOriginalSchemeRawSourceR50.original_raw_source

set_option quotPrecheck false in
local notation "D0" =>
  (show EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤ from by
    trace "EVEND_RAW_JOIN_V9_BEFORE_TYPED_CONSTRUCTOR"
    refine @EvenDOriginalSchemeRawSourceR50.original_raw_source
      k inferInstance inferInstance G S B X
      inferInstance inferInstance inferInstance inferInstance inferInstance
      a M b hab Gamma inferInstance chosen r horder hspan
      l y e he phi f hphi hnorm sigma F eta heta hetaInjective hbase hfixed
      hactor houter graph hpoint U J i inferInstance leviRadical graphRadical
      hGraph j hi hj hft hqc haff hred hQuotient hOrbit Q T step
      p inferInstance hp C hInt ell ?_ ?_ ?_ ?_
    · trace "EVEND_RAW_JOIN_V9_GRAPH_FIELD"
      exact hgraphField
    · trace "EVEND_RAW_JOIN_V9_LEVI"
      exact hLevi
    · trace "EVEND_RAW_JOIN_V9_STEP"
      exact hstep
    · trace "EVEND_RAW_JOIN_V9_IMAGE"
      exact hImage)


variable
  (series : Set (Irr M))
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))


/-- The literal ordinary comparison, abstracted only to avoid repeatedly
elaborating dependent trace types on the large constructed source. -/
private def ordinaryComparison
    (raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤)
    (V : TrialityOriginalSkewSourceR50.SkewData raw.k N0 ((N0).subgroupOf L0)) : Prop :=
  ∀ beta ∈ series,
    FiniteBimoduleContractionR8.contract
      (eulerTrace raw.C
        (EvenDOriginalNormalOperatorsR50.varyingComparison N0 L0 ⊤ raw V).target
        raw.ell
        (EvenDOriginalNormalOperatorsR50.varyingComparison N0 L0 ⊤ raw V).targetAction)
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => (R beta.closureValue ((normalEquiv a).symm n) : ℂ)

/-- The literal radical comparison on the same abstract source and varying data. -/
private def radicalComparison
    (raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤)
    (V : TrialityOriginalSkewSourceR50.SkewData raw.k N0 ((N0).subgroupOf L0)) : Prop :=
  ∀ beta ∈ series, ∃ shift : ℕ,
    FiniteBimoduleContractionR8.contract raw.normalTrace
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace raw.C
            (EvenDOriginalNormalOperatorsR50.varyingComparison N0 L0 ⊤ raw V).source
            raw.ell
            (EvenDOriginalNormalOperatorsR50.varyingComparison N0 L0 ⊤ raw V).sourceAction)
          (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) n

/-- This private constructor is applied publicly only to the original D0. -/
private def operatorInput
    (raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤)
    (V : TrialityOriginalSkewSourceR50.SkewData raw.k N0 ((N0).subgroupOf L0))
    (hSupport : SupportInput raw.C) (hIso : IsomorphismTransportInput raw.C)
    (hOrdinary : ordinaryComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) (R := R) raw V)
    (hRadical : radicalComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) raw V) :
    EvenDOriginalOperatorGeometryR50.Input a M b hab series R where
  raw := raw
  varying := V
  support := hSupport
  iso := hIso
  ordinary := hOrdinary
  radical := hRadical

/-- Construct the existing preselection operator interface from the actual
original scheme constructor, keeping the constant and varying varieties distinct. -/
def original_raw_operator_input
  (V : TrialityOriginalSkewSourceR50.SkewData (D0).k N0 ((N0).subgroupOf L0))
  (hSupport : SupportInput (D0).C) (hIso : IsomorphismTransportInput (D0).C)
  (hOrdinary : ordinaryComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) (R := R) D0 V)
  (hRadical : radicalComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) D0 V) :
    EvenDOriginalOperatorGeometryR50.Input a M b hab series R := by
  refine operatorInput (a := a) (M := M) (b := b) (hab := hab) (series := series) (R := R)
    D0 V hSupport hIso ?_ ?_
  · exact hOrdinary
  · exact hRadical

/-- The same original M-series now reaches the full character stabilizer.
Neither a selected-beta Source nor a matched-pair outcome is a parameter. -/
theorem original_raw_operator_full_stabilizer
  (V : TrialityOriginalSkewSourceR50.SkewData (D0).k N0 ((N0).subgroupOf L0))
  (hSupport : SupportInput (D0).C) (hIso : IsomorphismTransportInput (D0).C)
  (hOrdinary : ordinaryComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) (R := R) D0 V)
  (hRadical : radicalComparison (a := a) (M := M) (b := b) (hab := hab) (series := series) D0 V)
    (chi : Irr S) (sign : ℕ)
    (hUnique : ∃! beta : Irr M, beta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^sign * R beta.closureValue n : ℂ))
    (hStable : ∀ z beta, beta ∈ series →
      Irr.domainConjugate (b z) beta ∈ series)
    (hCovariance : ∀ z beta, beta ∈ series → ∀ n,
      R (Irr.domainConjugate (b z) beta).closureValue n =
        R beta.closureValue (a z n))
    (hGalois : ∀ beta, beta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      R (fun m => tau (beta.closureValue m)) n = tau (R beta.closureValue n))
    (hproper : M ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (hchi : ∀ z n, chi (a z n) = chi n)
    (hfull : ∀ actor : fullAmbient chi, ∃ n : S, ∃ z : B,
      actor.val = MulAut.conj n * a z)
    (hBrauer : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi)) := by
  have consume (input : EvenDOriginalOperatorGeometryR50.Input a M b hab series R) :
      Nonempty (CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi)) := by
    obtain ⟨beta, hbeta, hsigned, hfields, P, hP⟩ :=
      EvenDOriginalOneGraphSelectedLeviR48.original_one_graph_selected_Levi
        a M b hab chi R series sign hUnique hStable hCovariance hGalois
        (fun beta hb hs => Classical.choice
          (EvenDOriginalOperatorGeometryR50.source_for_selected
            a M b hab series R input chi beta hb sign hs))
        hproper hcentre houter hchi hfull hBrauer
    exact ⟨P⟩
  apply consume
  refine operatorInput (a := a) (M := M) (b := b) (hab := hab) (series := series) (R := R)
    D0 V hSupport hIso ?_ ?_
  · exact hOrdinary
  · exact hRadical

end Feit.EvenDOriginalRawOperatorApplicationR54
