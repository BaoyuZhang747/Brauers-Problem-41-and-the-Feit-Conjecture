import Feit.EvenDOriginalRawOperatorApplicationR54
import Feit.EvenDOriginalCharacterOperatorLeviR50

/-! Primitive original scheme data indexed by the actual correction y,l.
The norm equation is supplied by the retained character-root theorem and
is a parameter of the derived source, not a field asserting that source.
All geometry/ordinary comparisons remain exact original application data. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalPrimitiveOperatorContextR54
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
  (r : ℕ) (l : M) (y : S) (e : S →* X) (phi : MulAut S) (f : MulAut X)

local instance ambientFinite : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- Literal original geometry. No RawSource or operator Source is a field. -/
structure Geometry where
  Gamma : Subgroup B
  [gammaNormal : Gamma.Normal]
  chosen : B
  horder : orderOf (QuotientGroup.mk' Gamma chosen) = r + 1
  hspan : Gamma ⊔ Subgroup.zpowers chosen = ⊤
  he : Function.Injective e
  hphi : ∀ v : S, e (phi v) = f (e v)
  sigma : End G
  F : End G
  eta : X →* (base k ⟶ G.X)
  heta : ∀ x : X, eta (f x) = GroupSchemeFixedPointActionR8.pointEnd k sigma (eta x)
  hetaInjective : Function.Injective eta
  hbase : sigma ^ (r + 1) = F
  hfixed : ∀ v : S, GroupSchemeFixedPointActionR8.pointEnd k F (eta (e v)) = eta (e v)
  hactor : a chosen = MulAut.conj ((l : S) * y) * phi
  houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1
  graph : Gamma →* Aut G
  hpoint : ∀ (g : Gamma) (s : S),
    eta (e s) ≫ (graph g).hom.hom.hom = eta (e (a g.val s))
  hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) =
      (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G) ≫
        (graph (conjugationAction Gamma chosen g)).hom
  U : Grp (Over (Spec (CommRingCat.of k)))
  J : Grp (Over (Spec (CommRingCat.of k)))
  i : U ⟶ G
  [mono_i : Mono i]
  leviRadical : M → Aut U
  graphRadical : Gamma → Aut U
  hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
    (i := i) ((eta.comp e) m.val) (leviRadical m).hom
  hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i
  j : J ⟶ product G (r + 1)
  hi : IsClosedImmersion (productMap i (r + 1)).hom.hom.left
  [hj : IsClosedImmersion j.hom.hom.left]
  hft : LocallyOfFiniteType (product G (r + 1)).X.hom
  hqc : QuasiCompact (product G (r + 1)).X.hom
  haff : IsAffine (product G (r + 1)).X.left
  hred : IsReduced (product G (r + 1)).X.left
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k
  hOrbit : ReducedOrbitImmersionInputR8.Statement k
  Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1))
  T : QuotientData k (product G (r + 1)) J j
  step : product U (r + 1) ⟶ J
  hstep : productMap i (r + 1) ≫ skewEnd G
      ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G (eta.comp e) graph hpoint)
        (powerElement (E6O8OriginalKernelCoordinatesR44.kernel a Gamma
          (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab chosen)))
      (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G)
      (r + 1) = step ≫ j
  hImage : (productMap i (r + 1) ≫ skewEnd G
      ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G (eta.comp e) graph hpoint)
        (powerElement (E6O8OriginalKernelCoordinatesR44.kernel a Gamma
          (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab chosen)))
      (GroupSchemeInnerEndR12.innerEnd k G (eta (e (l : S) * e y)) * sigma : End G)
      (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker
  p : ℕ
  [characteristic : CharP k p]
  hp : p.Prime
  C : PublishedCompactSupport k p
  hInt : IntegerTraceInput C
  ell : CoefficientPrime p

attribute [local irreducible] GroupSchemeInnerEndR12.innerEnd

/-- The selected original norm feeds the already checked original constructor. -/
def Geometry.raw (D : Geometry k G a M b hab r l y e phi f)
    (hnorm : CorrectedAutomorphismNormR6.orderedNorm f (e (l : S) * e y) (r + 1) = 1) :
    EvenDOriginalOrdinaryPreimageR48.RawSource (normal a) (lower a M b hab) ⊤ := by
  letI := D.gammaNormal
  letI := D.mono_i
  letI := D.hj
  letI := D.characteristic
  refine @EvenDOriginalSchemeRawSourceR50.original_raw_source
    k inferInstance inferInstance G S B X
    inferInstance inferInstance inferInstance inferInstance inferInstance
    a M b hab D.Gamma inferInstance D.chosen r D.horder D.hspan
    l y e D.he phi f D.hphi hnorm D.sigma D.F D.eta D.heta D.hetaInjective D.hbase D.hfixed
    D.hactor D.houter D.graph D.hpoint D.U D.J D.i inferInstance D.leviRadical D.graphRadical
    D.hGraph D.j D.hi inferInstance D.hft D.hqc D.haff D.hred D.hQuotient D.hOrbit D.Q D.T D.step
    D.p inferInstance D.hp D.C D.hInt D.ell ?_ ?_ ?_ ?_
  · exact D.hgraphField
  · exact D.hLevi
  · exact D.hstep
  · exact D.hImage

variable (series : Set (Irr M))
  (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))

/-- Primitive comparisons on a derived raw source; no selected beta outcome. -/
structure Operators (raw : EvenDOriginalOrdinaryPreimageR48.RawSource
    (normal a) (lower a M b hab) ⊤) where
  varying : TrialityOriginalSkewSourceR50.SkewData raw.k (normal a)
    ((normal a).subgroupOf (lower a M b hab))
  support : SupportInput raw.C
  iso : IsomorphismTransportInput raw.C
  ordinary : ∀ beta ∈ series,
    FiniteBimoduleContractionR8.contract
      (eulerTrace raw.C
        (EvenDOriginalNormalOperatorsR50.varyingComparison (normal a) (lower a M b hab) ⊤ raw varying).target
        raw.ell
        (EvenDOriginalNormalOperatorsR50.varyingComparison (normal a) (lower a M b hab) ⊤ raw varying).targetAction)
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => (R beta.closureValue ((normalEquiv a).symm n) : ℂ)
  radical : ∀ beta ∈ series, ∃ shift : ℕ,
    FiniteBimoduleContractionR8.contract raw.normalTrace
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) =
        fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace raw.C
            (EvenDOriginalNormalOperatorsR50.varyingComparison (normal a) (lower a M b hab) ⊤ raw varying).source
            raw.ell
            (EvenDOriginalNormalOperatorsR50.varyingComparison (normal a) (lower a M b hab) ⊤ raw varying).sourceAction)
          (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta : _ → ℂ) n

/-- The source is internally derived from the exact indexed geometric data. -/
abbrev Context
    (hnorm : CorrectedAutomorphismNormR6.orderedNorm f (e (l : S) * e y) (r + 1) = 1) :=
  Σ D : Geometry k G a M b hab r l y e phi f,
    Operators a M b hab series R (Geometry.raw k G a M b hab r l y e phi f D hnorm)

def Context.input
    {hnorm : CorrectedAutomorphismNormR6.orderedNorm f (e (l : S) * e y) (r + 1) = 1}
    (D : Context k G a M b hab r l y e phi f series R hnorm) :
    EvenDOriginalOperatorGeometryR50.Input a M b hab series R where
  raw := Geometry.raw k G a M b hab r l y e phi f D.1 hnorm
  varying := D.2.varying
  support := D.2.support
  iso := D.2.iso
  ordinary := D.2.ordinary
  radical := D.2.radical

end Feit.EvenDOriginalPrimitiveOperatorContextR54

namespace Feit.EvenDOriginalPrimitiveOperatorContextR54
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open SelectorStabilizerGeometryR2 EvenDOriginalBranchEmbeddingR46
open EvenDOriginalCyclicLeviActorR50 EvenDOriginalCharacterRootR50

local instance {S : Type} [Group S] [Finite S] : Finite (MulAut S) :=
  Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
local instance {S : Type} [Group S] [Finite S] (sigma : MulAut S) :
    Finite (S ⋊[(Subgroup.zpowers sigma).subtype] Subgroup.zpowers sigma) :=
  Finite.of_equiv (S × Subgroup.zpowers sigma) SemidirectProduct.equivProd.symm

/-- Same selected y,l and norm feed primitive original geometry, then the
retained character/root/cyclic/constituent proof. The period is positive r+1,
exactly the positive-period convention of the original raw-source constructor. -/
theorem original_character_from_primitive_geometry
    (k : Type) [Field k] [IsAlgClosed k]
    (Gscheme : Grp (Over (Spec (CommRingCat.of k))))
    {G0 : Type} [Group G0]
    {S X T D Q Qstar : Type} [Group S] [Finite S] [Group T] [Group D]
    [Group Q] [Group Qstar] [MulAction (MulAut S) X]
    (x : X) (M : Subgroup S)
    (lower : MulAction.stabilizer (MulAut S) x →* MulAut M)
    (dualLevi : X → Subgroup T) (i : D →* T) (s : T)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (globalSeries : T → Set (Irr S)) (rationalSeries : T → Set (Irr M))
    (phi : MulAut S) (phiStar : MulAut T) (chi : Irr S)
    (hchi : chi∈globalSeries s) (hchiFixed : Irr.automorphism phi chi=chi)
    (hfieldCovariance : ∀ t psi, psi∈globalSeries t ↔
      Irr.automorphism phi psi∈globalSeries (phiStar t))
    (hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hdual : dualLevi (phi • x)=(dualLevi x).map phiStar.toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ n : S, a=MulAut.conj n • b)
    (dualAction : MulAction.stabilizer (MulAut S) x → MulAut T)
    (hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut S) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom)
    (hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t))
    (hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := S) x →* Q) (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ n : primalNormalizer (S := S) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q n)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (n : S),n.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (hqker : q.ker=M.comap (primalNormalizer (S := S) x).subtype)
    (hqstar : Function.Surjective qstar)
    (hqstarKer : qstar.ker=(dualLevi x).comap
      (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype))
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : S)∈MulAction.stabilizer (MulAut S) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : S),hLeviInner m⟩=MulAut.conj m)
    (hnonempty : ∃ psi, psi∈rationalSeries s)
    (hLowerPartition : ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      (∃ psi, psi∈rationalSeries (i (d : D)*s*(i (d : D))⁻¹) ∧
        psi∈rationalSeries s) →
        ∃ l : (dualLevi x).comap
          (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=i (l.val : D)*s*(i (l.val : D))⁻¹)
    (F f : MulAut G0) (r : ℕ) (hroot : f^(r + 1)=F)
    (e : S →* G0) (he : Function.Injective e)
    (hfixed : ∀ g : G0, F g=g ↔ ∃ v : S, e v=g)
    (hphi : ∀ v : S, e (phi v)=f (e v))
    (primalLevi : X → Subgroup G0)
    (hLevi : ∀ v : S, e v∈primalLevi x ↔ v∈M)
    (hLeviAction : ∀ y : S,
      primalLevi ((MulAut.conj y*phi) • x)=
        (primalLevi x).map (MulAut.conj (e y)*f).toMonoidHom)
    (hFstable : (primalLevi x).map F.toMonoidHom=primalLevi x)
    (hLangLevi : Function.Surjective
      (fun v : primalLevi x => v⁻¹*leviRestriction (primalLevi x) F hFstable v))
    (hLangRoot : Function.Surjective (fun v : G0 => v⁻¹*f v))
    (houter : ∀ z : Subgroup.zpowers phi,
      z.val∈(MulAut.conj : S →* MulAut S).range → z=1)
    (hLower : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ m : M, (lower a m : S)=a.val m)
    {O : Type} [Group O] (rho : O →* MulAut S)
    (hNormalForm : ∀ a : MulAut S, ∃ n : S, ∃ o : O,
      a=MulAut.conj n*rho o)
    (hSelected : ((automorphisms chi).comap rho).map rho=Subgroup.zpowers phi)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (sign : ℕ)
    (hUnique : ∃! beta : Irr M, beta∈rationalSeries s ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ))
    (hDLCovariance : ∀ a : MulAction.stabilizer (MulAut S) x,
      ∀ beta, beta∈rationalSeries s → ∀ n,
      R (Irr.domainConjugate (lower a) beta).closureValue n=
        R beta.closureValue (a.val n))
    (hGalois : ∀ beta, beta∈rationalSeries s →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      R (fun m => tau (beta.closureValue m)) n=tau (R beta.closureValue n))
    (geometry : ∀ (y : S) (l : M)
      (hp : MulAut.conj ((l : S)*y)*phi∈pairStabilizer x lower (rationalSeries s))
      (hnorm : orderedNorm f (e (l : S)*e y) (r + 1)=1),
      (element G0 (e (l : S)*e y) f)^(r + 1)=element G0 1 F →
      Context k Gscheme
        (Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi)).subtype M
        (cyclicLower x M lower (rationalSeries s) _ hp)
        (cyclicLower_apply x M lower (rationalSeries s) _ hp hLower)
        r l y e phi f (rationalSeries s) R hnorm)
    (hproper : M≠⊤) (hcentre : Subgroup.center S=⊥)
    (hBrauer : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H) :
    ∃ beta : Irr M, beta∈rationalSeries s ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) ∧
      chi.field≤beta.field ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        ∃ eM : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(eM m).val,(eM m).property.1⟩=(m : S)) ∧
          (∀ m, P.pair.alpha.character (eM m)=beta.realization.character m) ∧
          P.pair.alpha.field=beta.field := by
  apply EvenDOriginalCharacterOperatorLeviR50.original_character_operator_Levi
    x M lower dualLevi i s hcentral globalSeries rationalSeries phi phiStar chi
    hchi hchiFixed hfieldCovariance hpartition hdual hclasses dualAction
    hdualNormalizer hglobalCovariance hcovariance Fstar hrational q hq qstar duality
    hrepresentative hqker hqstar hqstarKer hLeviInner hLowerInner hnonempty
    hLowerPartition F f (r + 1) hroot e he hfixed hphi primalLevi hLevi hLeviAction
    hFstable hLangLevi hLangRoot houter hLower rho hNormalForm hSelected
    R sign hUnique hDLCovariance hGalois ?_ hproper hcentre hBrauer
  intro y l hp hnorm hpower
  exact Context.input k Gscheme
    (Subgroup.zpowers (MulAut.conj ((l : S)*y)*phi)).subtype M
    (cyclicLower x M lower (rationalSeries s) _ hp)
    (cyclicLower_apply x M lower (rationalSeries s) _ hp hLower)
    r l y e phi f (rationalSeries s) R (geometry y l hp hnorm hpower)

end Feit.EvenDOriginalPrimitiveOperatorContextR54
