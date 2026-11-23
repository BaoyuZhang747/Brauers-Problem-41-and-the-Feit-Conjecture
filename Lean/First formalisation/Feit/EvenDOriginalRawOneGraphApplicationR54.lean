import Feit.EvenDOriginalSchemeRawSourceR50
import Feit.EvenDOriginalOneGraphOrdinaryLeviR48

/-! Direct executable composition on the same original S and chi.
The corrected original actor constructs RawSource internally, then the
ordinary-series theorem constructs the selected lower character and the
full-stabilizer matched pair. No RawSource, selected character, virtual,
pairing or matched conclusion is an input to this combined application.

The original norm/correction, Levi and full-actor coordinate obligations
are retained explicitly. They are internal model obligations for existing
native producers, not new published assumptions or a claim of a complete
even-D family. This adapter makes no source-bundle inhabitance claim. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalRawOneGraphApplicationR54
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


/-- The same corrected raw geometry is actually consumed by the ordinary
Levi producer; its selected beta and full actor witness are derived. -/
theorem original_raw_one_graph_full_stabilizer
    (chi : Irr S)
    (R : ((N0).subgroupOf L0 → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (N0 → cyclotomicClosure))
    (series : Set (Irr ((N0).subgroupOf L0))) (sgn d : ℕ)
    (hSigned : ∃! theta : Irr ((N0).subgroupOf L0), theta ∈ series ∧
      ∀ n, EvenDOriginalVirtualMatchedR44.upper a chi n =
        ((-1 : cyclotomicClosure)^sgn * R theta.closureValue n : ℂ))
    (hseries : ∀ (h : L0) (theta : Irr ((N0).subgroupOf L0)), theta ∈ series →
      Irr.domainConjugate (conjugationAction ((N0).subgroupOf L0) h) theta ∈ series)
    (hCovariance : ∀ (h : L0) (theta : Irr ((N0).subgroupOf L0)), theta ∈ series → ∀ n : N0,
      R (Irr.domainConjugate (conjugationAction ((N0).subgroupOf L0) h) theta).closureValue n =
        R theta.closureValue (conjugationAction N0 h.val n))
    (hGalois : ∀ (theta : Irr ((N0).subgroupOf L0)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N0),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
    (hComparison :
      let raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤ := D0
      ∀ (theta : Irr ((N0).subgroupOf L0)), theta ∈ series →
        FiniteBimoduleContractionR8.contract raw.normalTrace (theta : _ → ℂ) =
          fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ))
    (hproper : M ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (hchi : ∀ z n, chi (a z n) = chi n)
    (hfull : ∀ actor : fullAmbient chi, ∃ n : S, ∃ z : B,
      actor.val = MulAut.conj n * a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi)) := by
  have consume
      (raw : EvenDOriginalOrdinaryPreimageR48.RawSource N0 L0 ⊤)
      (comparison : ∀ (theta : Irr ((N0).subgroupOf L0)), theta ∈ series →
        FiniteBimoduleContractionR8.contract raw.normalTrace (theta : _ → ℂ) =
          fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ)) :
      Nonempty (CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi)) := by
    trace "EVEND_RAW_JOIN_V16_ABSTRACT_CONSUMER"
    obtain ⟨theta, ht, hsigned, beta, hback, hfield, P, hP⟩ :=
      EvenDOriginalOneGraphOrdinaryLeviR48.original_one_graph_ordinary_Levi
        a M b hab raw chi R series sgn d hSigned hseries hCovariance hGalois
        comparison hproper hcentre houter hchi hfull hBrauer
    exact ⟨P⟩
  trace "EVEND_RAW_JOIN_V16_CONCRETE_APPLICATION"
  refine consume D0 ?_
  trace "EVEND_RAW_JOIN_V16_SAME_COMPARISON"
  exact hComparison

end Feit.EvenDOriginalRawOneGraphApplicationR54
