import Feit.EvenDOriginalQuotientBranchR47

/-! A precise raw geometric input for either actor subgroup in Case3.
Every field is copied from the original quotient producer telescope:
finite actions, quotient geometry, compact-support theory, ordinary-series
identities and common-Levi conjugacy. No virtual character, pairing,
Branch output or matched conclusion is a source field. This input record
and forwarding theorem earn no separate mathematical credit; they permit
the two actual producer invocations in the full original conclusion. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalQuotientSourceR48
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 CoprimeMultiplicitySourceGeometryR2
open E6O8OriginalKernelCoordinatesR44 EvenDOriginalLeviKernelR45
open EvenDOriginalLeviKernelIdentitiesR45 EvenDOriginalLeviKernelFieldR45
open EvenDOriginalFieldQuotientR46

open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

local instance ambientFinite {S B : Type} [Group S] [Group B]
    [Finite S] [Finite B] (a : B →* MulAut S) : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

structure Source {S : Type} [Group S] [Finite S] (chi : Irr S)
    (Hcommon : Subgroup (fullAmbient chi)) (Mcommon : Subgroup S)
    (Rcommon : (Mcommon → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (Ecommon : Set (Irr Mcommon)) (scommon : ℕ) where
  B : Type
  [sourceInstance0 : Group B]
  [sourceInstance1 : Finite B]
  a : B →* MulAut S
  M : Subgroup S
  b : B →* MulAut M
  hab : ∀ z m, (b z m : S)=a z m
  Gamma : Subgroup B
  [sourceInstance2 : Gamma.Normal]
  sigma : B
  r : ℕ
  hfieldOrder : orderOf (QuotientGroup.mk' Gamma sigma)=r+1
  hspan : Gamma ⊔ Subgroup.zpowers sigma=⊤
  k : Type
  [sourceInstance3 : Field k]
  [sourceInstance4 : IsAlgClosed k]
  U : Grp (Over (Spec (CommRingCat.of k)))
  G : Grp (Over (Spec (CommRingCat.of k)))
  J : Grp (Over (Spec (CommRingCat.of k)))
  i : U ⟶ G
  [sourceInstance5 : Mono i]
  e : S →* (base k ⟶ G.X)
  he : Function.Injective e
  graph : Gamma →* Aut G
  hpoint : ∀ (g : Gamma) (s : S), e s ≫ (graph g).hom.hom.hom=e (a g.val s)
  psi : End G
  F : End G
  hfield : ∀ s, e s ≫ psi.hom.hom=e (a sigma s)
  hfixed : ∀ s, e s ≫ F.hom.hom=e s
  hroot : psi^(r+1)=F
  hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ psi=psi ≫ (graph (conjugationAction Gamma sigma g)).hom
  leviRadical : M → Aut U
  graphRadical : Gamma → Aut U
  hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
    (i:=i) (e m.val) (leviRadical m).hom
  hGraph : ∀ g : Gamma, i ≫ (graph g).hom=(graphRadical g).hom ≫ i
  hcentre : Subgroup.center S=⊥
  houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1
  j : J ⟶ product G (r+1)
  hi : IsClosedImmersion (productMap i (r+1)).hom.hom.left
  [hj : IsClosedImmersion j.hom.hom.left]
  hft : LocallyOfFiniteType (product G (r+1)).X.hom
  hqc : QuasiCompact (product G (r+1)).X.hom
  haff : IsAffine (product G (r+1)).X.left
  hred : IsReduced (product G (r+1)).X.left
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k
  hOrbit : ReducedOrbitImmersionInputR8.Statement k
  Q : QuotientData k (product G (r+1)) (product U (r+1)) (productMap i (r+1))
  T : QuotientData k (product G (r+1)) J j
  step : product U (r+1) ⟶ J
  hstep : (productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) psi (r+1))=step ≫ j
  hImage : ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) psi (r+1))).hom.hom.left.ker=j.hom.hom.left.ker
  p : ℕ
  [sourceInstance7 : CharP k p]
  hp : p.Prime
  C : PublishedCompactSupport k p
  hInt : IntegerTraceInput C
  ell : CoefficientPrime p
  hchi : ∀ z s, chi (a z s)=chi s
  R : (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab) → cyclotomicClosure) →ₗ[cyclotomicClosure] ((EvenDOriginalAmbientFibreR44.normal a) → cyclotomicClosure)
  series : Set (Irr (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab)))
  s : ℕ
  d : ℕ
  hSigned : ∃! theta : Irr (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab)), theta ∈ series ∧
      ∀ n, EvenDOriginalVirtualMatchedR44.upper a chi n=
        ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)
  hseries : ∀ (z : (EvenDOriginalAmbientFibreR44.lower a M b hab)) (theta : Irr (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab))), theta ∈ series →
      Irr.domainConjugate (conjugationAction (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab)) z) theta ∈ series
  hCovariance : ∀ (z : (EvenDOriginalAmbientFibreR44.lower a M b hab)) (theta : Irr (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab))), theta ∈ series → ∀ n : (EvenDOriginalAmbientFibreR44.normal a),
      R (Irr.domainConjugate (conjugationAction (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab)) z) theta).closureValue n=
        R theta.closureValue (conjugationAction (EvenDOriginalAmbientFibreR44.normal a) z.val n)
  hGalois : ∀ (theta : Irr (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab))), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : (EvenDOriginalAmbientFibreR44.normal a)),
        R (fun m => tau (theta.closureValue m)) n=tau (R theta.closureValue n)
  hComparison : ∀ (theta : Irr (Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab))), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x : (EvenDOriginalAmbientFibreR44.normal a) × Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab) => eulerTrace C (HomogeneousLangGeometryR8.geometry k (productMap i (r+1)) j hi hj hft hqc haff hred hQuotient hOrbit Q T (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) psi (r+1)) step hstep) ell (ProperLeviRegularFiberActionR41.normalAction k i (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab) (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma) (EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (EvenDOriginalLeviKernelR45.radicalAction a M b hab Gamma k G e graph hpoint i leviRadical graphRadical hLevi hGraph) (original_radical_square a M b hab Gamma k G e graph hpoint i leviRadical graphRadical hLevi hGraph) r (Eq.trans (original_field_order a M b hab Gamma sigma) hfieldOrder) (original_field_generator a M b hab Gamma sigma hspan) psi (original_field_covariance a M b hab Gamma k G e graph hpoint sigma psi hfield hgraphField) j Q T (intersectionQuotient k (productMap i (r+1)) j hi hj hft hqc haff hQuotient) (canonicalOrbit k (productMap i (r+1)) j hi hj hft hqc haff hQuotient Q T) (canonicalOrbit_square k (productMap i (r+1)) j hi hj hft hqc haff hQuotient Q T) step hstep hImage (normalPoints a k G e) F ((fun n : (EvenDOriginalAmbientFibreR44.normal a) => hfixed (MulEquiv.symm (EvenDOriginalAmbientFibreR44.normalEquiv a) n))) (original_scheme_power a M b hab Gamma k G e graph hpoint sigma (r+1) (EvenDOriginalQuotientMatchedR46.original_field_period a sigma r k e he psi F hfield hfixed hroot houter) (Eq.trans (original_field_order a M b hab Gamma sigma) hfieldOrder) psi F hroot) (EvenDOriginalQuotientMatchedR46.original_normal_field a M b hab sigma k e psi hfield) (normal_intersection_le_kernel a M b hab Gamma) (original_intersection_inner a M b hab Gamma k G e graph hpoint))
          (x.1,intersectionEquiv (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab) x.2)) (theta : _ → ℂ)=
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ)
  c : S
  hConj : M.map (MulAut.conj c).toMonoidHom=Mcommon
  hLH : ((EvenDOriginalAmbientFibreR44.lower a M b hab)).map (EvenDOriginalBranchEmbeddingR46.embedding a chi hchi c) ≤ Hcommon
  hSign : (-1 : cyclotomicClosure)^s=(-1 : cyclotomicClosure)^scommon
  hSeriesTransport : ∀ beta : Irr M,
      beta ∈ EvenDOriginalBranchFromNormalR47.originalSeries a M b hab series →
      VirtualFiberProduct.pullbackIrr
        (EvenDOriginalConjugatedSeriesR46.lowerConjugation M Mcommon c hConj).symm beta ∈ Ecommon
  hOperatorTransport : ∀ beta : Irr M,
      beta ∈ EvenDOriginalBranchFromNormalR47.originalSeries a M b hab series → ∀ g : S,
      Rcommon (fun m => beta.closureValue
        ((EvenDOriginalConjugatedSeriesR46.lowerConjugation M Mcommon c hConj).symm m)) g=
      EvenDOriginalBranchFromNormalR47.originalOperator a M b hab R beta.closureValue (c⁻¹*g*c)

attribute [instance] Source.sourceInstance0 Source.sourceInstance1 Source.sourceInstance2 Source.sourceInstance3 Source.sourceInstance4 Source.sourceInstance5 Source.hj Source.sourceInstance7

namespace Source
variable {S : Type} [Group S] [Finite S] {chi : Irr S}
  {Hcommon : Subgroup (fullAmbient chi)} {Mcommon : Subgroup S}
  {Rcommon : (Mcommon → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)}
  {Ecommon : Set (Irr Mcommon)} {scommon : ℕ}
  (P : Source chi Hcommon Mcommon Rcommon Ecommon scommon)

def lower : Subgroup (fullAmbient chi) :=
  (EvenDOriginalAmbientFibreR44.lower P.a P.M P.b P.hab).map
    (embedding P.a chi P.hchi P.c)

/-- Invoke the actual geometric producer; its virtual and pairing are
constructed internally and then transported to the common original Levi. -/
theorem exists_branch :
    ∃ Q : EvenDOriginalCommonBranchR46.Branch chi Hcommon Mcommon Rcommon Ecommon scommon P.B,
      EvenDOriginalCommonBranchR46.lower chi Hcommon Mcommon Rcommon Ecommon scommon Q=P.lower := by
  exact EvenDOriginalQuotientBranchR47.original_toral_A1_branch
    P.a P.M P.b P.hab P.Gamma P.sigma P.r
    P.hfieldOrder P.hspan P.k P.i P.e P.he P.graph
    P.hpoint P.psi P.F P.hfield P.hfixed P.hroot P.hgraphField
    P.leviRadical P.graphRadical P.hLevi P.hGraph P.hcentre P.houter P.j
    P.hi P.hft P.hqc P.haff P.hred P.hQuotient P.hOrbit
    P.Q P.T P.step P.hstep P.hImage P.p P.hp
    P.C P.hInt P.ell chi P.hchi P.R P.series
    P.s P.d P.hSigned P.hseries P.hCovariance P.hGalois P.hComparison
    Mcommon Hcommon P.c P.hConj P.hLH Rcommon Ecommon
    scommon P.hSign P.hSeriesTransport P.hOperatorTransport

end Source
end Feit.EvenDOriginalQuotientSourceR48
