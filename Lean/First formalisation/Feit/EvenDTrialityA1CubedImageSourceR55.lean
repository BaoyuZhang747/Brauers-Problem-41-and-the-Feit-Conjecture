import Feit.EvenDTrialityA1CubedQuotientSourceR55
import Feit.AffineSchemeInjectiveImageR8

/-! The actual Case1 image on the SAME productMap/skewEnd.
The precise universal affine-group image theorem is the existing ED51-S9
registration (Milne corrected2022 Theorem3.34, including its image-Hopf-algebra
proof). Its coordinate injectivity yields schematic ideal equality by the
retained native affine-kernel theorem. No pointwise image substitution occurs.
J, j, step, their factorization and ideal equality are constructed once by a
fixed choice and used in every dependent comparison/quotient expression.
The comparison must concern this chosen J; no arbitrary old J is identified
definitionally and no missing cohomology transport is silently supplied.
Actual model, ordinary series, comparison and actor population remain INTERNAL.
The universal source statement is conditional, neither an axiom nor a proof. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityA1CubedImageSourceR55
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

open EvenDTrialityA1CubedQuotientSourceR55 (closedQuotient)

/-- The coordinate-injective part of Milne's actual image factorization. -/
structure ImageFactor (k : Type) [Field k]
    {U G : Grp (Over (Spec (CommRingCat.of k)))} (f : U ⟶ G) where
  J : Grp (Over (Spec (CommRingCat.of k)))
  step : U ⟶ J
  j : J ⟶ G
  closed : IsClosedImmersion j.hom.hom.left
  factorization : f = step ≫ j
  coordinate_injective : Function.Injective step.hom.hom.left.appTop

attribute [instance] ImageFactor.closed

/-- Narrow consequence of the already registered universal affine-group
homomorphism theorem and its image-Hopf-algebra proof, ED51-S9. -/
def AffineImageStatement (k : Type) [Field k] : Prop :=
  ∀ (U G : Grp (Over (Spec (CommRingCat.of k)))) (f : U ⟶ G),
    LocallyOfFiniteType U.X.hom → QuasiCompact U.X.hom → IsAffine U.X.left →
    LocallyOfFiniteType G.X.hom → QuasiCompact G.X.hom → IsAffine G.X.left →
    Nonempty (ImageFactor k f)

/-- Select the image of f; the separate actual closed inclusion supplies
finite type, quasicompactness and affineness of its domain. -/
def chosenImage (k : Type) [Field k]
    {U G : Grp (Over (Spec (CommRingCat.of k)))} (i f : U ⟶ G)
    (hi : IsClosedImmersion i.hom.hom.left)
    (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
    (haff : IsAffine G.X.left) (hImageInput : AffineImageStatement k) :
    ImageFactor k f := by
  letI := hi
  letI := hft
  letI := hqc
  letI := haff
  have hUft : LocallyOfFiniteType U.X.hom := by
    rw [← i.hom.hom.w]
    infer_instance
  have hUqc : QuasiCompact U.X.hom := by
    rw [← i.hom.hom.w]
    infer_instance
  have hUaff : IsAffine U.X.left := isAffine_of_isAffineHom i.hom.hom.left
  exact Classical.choice (hImageInput U G f hUft hUqc hUaff hft hqc haff)

/-- Literal equality of schematic image ideal sheaves, not point images. -/
theorem ImageFactor.kernel {k : Type} [Field k]
    {U G : Grp (Over (Spec (CommRingCat.of k)))} {f : U ⟶ G}
    (D : ImageFactor k f) (haff : IsAffine G.X.left) :
    f.hom.hom.left.ker = D.j.hom.hom.left.ker := by
  letI := haff
  have he : f.hom.hom.left = D.step.hom.hom.left ≫ D.j.hom.hom.left := by
    exact congrArg (fun m : U ⟶ G => m.hom.hom.left) D.factorization
  have hk : f.hom.hom.left.ker =
      (D.step.hom.hom.left ≫ D.j.hom.hom.left).ker :=
    congrArg (fun m : U.X.left ⟶ G.X.left => m.ker) he
  exact hk.trans (AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective
    D.step.hom.hom.left D.j.hom.hom.left D.coordinate_injective)

structure Input {S : Type} [Group S] [Finite S] (chi : Irr S)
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
  i : U ⟶ G
  [sourceInstance5 : Mono i]
  e : S →* (base k ⟶ G.X)
  he : Function.Injective e
  graph : Gamma →* Aut G
  hpoint : ∀ (g : Gamma) (s : S), e s ≫ (graph g).hom.hom.hom=e (a g.val s)
  Parameter : Type
  [parameterInstance : Group Parameter]
  parameter : Parameter
  hparameterOdd : Odd (orderOf parameter)
  hparameterNontrivial : 1 < orderOf parameter
  fieldStep : ℕ
  fieldDegree : ℕ
  twistSign : ℕ
  rationalSign : ℕ
  hfieldDegree : fieldDegree = fieldStep * (r + 1)
  hsmallParameter : parameter ^ (2 ^ fieldStep) = parameter ^ ((-1 : ℤ) ^ twistSign)
  hlargeParameter : parameter ^ (2 ^ fieldDegree) = parameter ^ ((-1 : ℤ) ^ rationalSign)
  graphInvolution : End G
  smallFrobenius : End G
  largeFrobenius : End G
  hInvolution : graphInvolution ^ 2 = 1
  hCommute : Commute graphInvolution smallFrobenius
  hFrobeniusPower : smallFrobenius ^ (r + 1) = largeFrobenius
  hfield : ∀ s, e s ≫ (graphInvolution ^ twistSign * smallFrobenius).hom.hom=e (a sigma s)
  hfixed : ∀ s, e s ≫ (graphInvolution ^ rationalSign * largeFrobenius).hom.hom=e s
  hgraphField : ∀ g : Gamma,
    (graph g).hom ≫ (graphInvolution ^ twistSign * smallFrobenius)=(graphInvolution ^ twistSign * smallFrobenius) ≫ (graph (conjugationAction Gamma sigma g)).hom
  leviRadical : M → Aut U
  graphRadical : Gamma → Aut U
  hLevi : ∀ m : M, HomogeneousQuotientTranslationsR8.Normalizes k
    (i:=i) (e m.val) (leviRadical m).hom
  hGraph : ∀ g : Gamma, i ≫ (graph g).hom=(graphRadical g).hom ≫ i
  hcentre : Subgroup.center S=⊥
  houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1
  hi : IsClosedImmersion (productMap i (r+1)).hom.hom.left
  hft : LocallyOfFiniteType (product G (r+1)).X.hom
  hqc : QuasiCompact (product G (r+1)).X.hom
  haff : IsAffine (product G (r+1)).X.left
  hred : IsReduced (product G (r+1)).X.left
  hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k
  hOrbit : ReducedOrbitImmersionInputR8.Statement k
  hImageInput : AffineImageStatement k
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
        (fun x : (EvenDOriginalAmbientFibreR44.normal a) × Subgroup.subgroupOf (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab) => eulerTrace C (HomogeneousLangGeometryR8.geometry k (productMap i (r+1)) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) hi ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).closed) hft hqc haff hred hQuotient hOrbit (closedQuotient k (productMap i (r+1)) hi hft hqc haff hQuotient) (closedQuotient k ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).closed) hft hqc haff hQuotient) (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1)) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).step) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).factorization)) ell (ProperLeviRegularFiberActionR41.normalAction k i (EvenDOriginalAmbientFibreR44.normal a) (EvenDOriginalAmbientFibreR44.lower a M b hab) (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma) (EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (EvenDOriginalLeviKernelR45.radicalAction a M b hab Gamma k G e graph hpoint i leviRadical graphRadical hLevi hGraph) (original_radical_square a M b hab Gamma k G e graph hpoint i leviRadical graphRadical hLevi hGraph) r (Eq.trans (original_field_order a M b hab Gamma sigma) hfieldOrder) (original_field_generator a M b hab Gamma sigma hspan) (graphInvolution ^ twistSign * smallFrobenius) (original_field_covariance a M b hab Gamma k G e graph hpoint sigma (graphInvolution ^ twistSign * smallFrobenius) hfield hgraphField) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) (closedQuotient k (productMap i (r+1)) hi hft hqc haff hQuotient) (closedQuotient k ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).closed) hft hqc haff hQuotient) (intersectionQuotient k (productMap i (r+1)) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) hi ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).closed) hft hqc haff hQuotient) (canonicalOrbit k (productMap i (r+1)) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) hi ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).closed) hft hqc haff hQuotient (closedQuotient k (productMap i (r+1)) hi hft hqc haff hQuotient) (closedQuotient k ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).closed) hft hqc haff hQuotient)) (canonicalOrbit_square k (productMap i (r+1)) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) hi ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).closed) hft hqc haff hQuotient (closedQuotient k (productMap i (r+1)) hi hft hqc haff hQuotient) (closedQuotient k ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).j) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).closed) hft hqc haff hQuotient)) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).step) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).factorization) ((chosenImage k (productMap i (r+1)) ((productMap i (r+1)) ≫ (skewEnd G ((EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint) (powerElement (kernel a Gamma (EvenDOriginalAmbientFibreR44.lower a M b hab)) (fieldLift a M b hab sigma))) (graphInvolution ^ twistSign * smallFrobenius) (r+1))) hi hft hqc haff hImageInput).kernel haff) (normalPoints a k G e) (graphInvolution ^ rationalSign * largeFrobenius) ((fun n : (EvenDOriginalAmbientFibreR44.normal a) => hfixed (MulEquiv.symm (EvenDOriginalAmbientFibreR44.normalEquiv a) n))) (original_scheme_power a M b hab Gamma k G e graph hpoint sigma (r+1) (EvenDOriginalQuotientMatchedR46.original_field_period a sigma r k e he (graphInvolution ^ twistSign * smallFrobenius) (graphInvolution ^ rationalSign * largeFrobenius) hfield hfixed (EvenDTrialityA1CubedParityR51.original_corrected_field_power parameter hparameterOdd hparameterNontrivial fieldStep fieldDegree (r+1) twistSign rationalSign hfieldDegree hsmallParameter hlargeParameter graphInvolution smallFrobenius largeFrobenius hInvolution hCommute hFrobeniusPower) houter) (Eq.trans (original_field_order a M b hab Gamma sigma) hfieldOrder) (graphInvolution ^ twistSign * smallFrobenius) (graphInvolution ^ rationalSign * largeFrobenius) (EvenDTrialityA1CubedParityR51.original_corrected_field_power parameter hparameterOdd hparameterNontrivial fieldStep fieldDegree (r+1) twistSign rationalSign hfieldDegree hsmallParameter hlargeParameter graphInvolution smallFrobenius largeFrobenius hInvolution hCommute hFrobeniusPower)) (EvenDOriginalQuotientMatchedR46.original_normal_field a M b hab sigma k e (graphInvolution ^ twistSign * smallFrobenius) hfield) (normal_intersection_le_kernel a M b hab Gamma) (original_intersection_inner a M b hab Gamma k G e graph hpoint))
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

attribute [instance] Input.sourceInstance0 Input.sourceInstance1 Input.sourceInstance2 Input.sourceInstance3 Input.sourceInstance4 Input.sourceInstance5 Input.sourceInstance7 Input.parameterInstance

variable {S : Type} [Group S] [Finite S] {chi : Irr S}
  {Hcommon : Subgroup (fullAmbient chi)} {Mcommon : Subgroup S}
  {Rcommon : (Mcommon → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)}
  {Ecommon : Set (Irr Mcommon)} {scommon : ℕ}

/-- Build the accepted quotient input from this exact image choice. -/
def Input.toInput (D : Input chi Hcommon Mcommon Rcommon Ecommon scommon) :
    EvenDTrialityA1CubedQuotientSourceR55.Input chi Hcommon Mcommon Rcommon Ecommon scommon where
  B := D.B
  sourceInstance0 := D.sourceInstance0
  sourceInstance1 := D.sourceInstance1
  a := D.a
  M := D.M
  b := D.b
  hab := D.hab
  Gamma := D.Gamma
  sourceInstance2 := D.sourceInstance2
  sigma := D.sigma
  r := D.r
  hfieldOrder := D.hfieldOrder
  hspan := D.hspan
  k := D.k
  sourceInstance3 := D.sourceInstance3
  sourceInstance4 := D.sourceInstance4
  U := D.U
  G := D.G
  J := (chosenImage D.k (productMap D.i (D.r+1)) ((productMap D.i (D.r+1)) ≫ (skewEnd D.G ((EvenDOriginalLeviKernelR45.action D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint) (powerElement (kernel D.a D.Gamma (EvenDOriginalAmbientFibreR44.lower D.a D.M D.b D.hab)) (fieldLift D.a D.M D.b D.hab D.sigma))) (D.graphInvolution ^ D.twistSign * D.smallFrobenius) (D.r+1))) D.hi D.hft D.hqc D.haff D.hImageInput).J
  i := D.i
  sourceInstance5 := D.sourceInstance5
  e := D.e
  he := D.he
  graph := D.graph
  hpoint := D.hpoint
  Parameter := D.Parameter
  parameterInstance := D.parameterInstance
  parameter := D.parameter
  hparameterOdd := D.hparameterOdd
  hparameterNontrivial := D.hparameterNontrivial
  fieldStep := D.fieldStep
  fieldDegree := D.fieldDegree
  twistSign := D.twistSign
  rationalSign := D.rationalSign
  hfieldDegree := D.hfieldDegree
  hsmallParameter := D.hsmallParameter
  hlargeParameter := D.hlargeParameter
  graphInvolution := D.graphInvolution
  smallFrobenius := D.smallFrobenius
  largeFrobenius := D.largeFrobenius
  hInvolution := D.hInvolution
  hCommute := D.hCommute
  hFrobeniusPower := D.hFrobeniusPower
  hfield := D.hfield
  hfixed := D.hfixed
  hgraphField := D.hgraphField
  leviRadical := D.leviRadical
  graphRadical := D.graphRadical
  hLevi := D.hLevi
  hGraph := D.hGraph
  hcentre := D.hcentre
  houter := D.houter
  j := (chosenImage D.k (productMap D.i (D.r+1)) ((productMap D.i (D.r+1)) ≫ (skewEnd D.G ((EvenDOriginalLeviKernelR45.action D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint) (powerElement (kernel D.a D.Gamma (EvenDOriginalAmbientFibreR44.lower D.a D.M D.b D.hab)) (fieldLift D.a D.M D.b D.hab D.sigma))) (D.graphInvolution ^ D.twistSign * D.smallFrobenius) (D.r+1))) D.hi D.hft D.hqc D.haff D.hImageInput).j
  hi := D.hi
  hj := (chosenImage D.k (productMap D.i (D.r+1)) ((productMap D.i (D.r+1)) ≫ (skewEnd D.G ((EvenDOriginalLeviKernelR45.action D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint) (powerElement (kernel D.a D.Gamma (EvenDOriginalAmbientFibreR44.lower D.a D.M D.b D.hab)) (fieldLift D.a D.M D.b D.hab D.sigma))) (D.graphInvolution ^ D.twistSign * D.smallFrobenius) (D.r+1))) D.hi D.hft D.hqc D.haff D.hImageInput).closed
  hft := D.hft
  hqc := D.hqc
  haff := D.haff
  hred := D.hred
  hQuotient := D.hQuotient
  hOrbit := D.hOrbit
  step := (chosenImage D.k (productMap D.i (D.r+1)) ((productMap D.i (D.r+1)) ≫ (skewEnd D.G ((EvenDOriginalLeviKernelR45.action D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint) (powerElement (kernel D.a D.Gamma (EvenDOriginalAmbientFibreR44.lower D.a D.M D.b D.hab)) (fieldLift D.a D.M D.b D.hab D.sigma))) (D.graphInvolution ^ D.twistSign * D.smallFrobenius) (D.r+1))) D.hi D.hft D.hqc D.haff D.hImageInput).step
  hstep := (chosenImage D.k (productMap D.i (D.r+1)) ((productMap D.i (D.r+1)) ≫ (skewEnd D.G ((EvenDOriginalLeviKernelR45.action D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint) (powerElement (kernel D.a D.Gamma (EvenDOriginalAmbientFibreR44.lower D.a D.M D.b D.hab)) (fieldLift D.a D.M D.b D.hab D.sigma))) (D.graphInvolution ^ D.twistSign * D.smallFrobenius) (D.r+1))) D.hi D.hft D.hqc D.haff D.hImageInput).factorization
  hImage := (chosenImage D.k (productMap D.i (D.r+1)) ((productMap D.i (D.r+1)) ≫ (skewEnd D.G ((EvenDOriginalLeviKernelR45.action D.a D.M D.b D.hab D.Gamma D.k D.G D.e D.graph D.hpoint) (powerElement (kernel D.a D.Gamma (EvenDOriginalAmbientFibreR44.lower D.a D.M D.b D.hab)) (fieldLift D.a D.M D.b D.hab D.sigma))) (D.graphInvolution ^ D.twistSign * D.smallFrobenius) (D.r+1))) D.hi D.hft D.hqc D.haff D.hImageInput).kernel D.haff
  p := D.p
  sourceInstance7 := D.sourceInstance7
  hp := D.hp
  C := D.C
  hInt := D.hInt
  ell := D.ell
  hchi := D.hchi
  R := D.R
  series := D.series
  s := D.s
  d := D.d
  hSigned := D.hSigned
  hseries := D.hseries
  hCovariance := D.hCovariance
  hGalois := D.hGalois
  hComparison := D.hComparison
  c := D.c
  hConj := D.hConj
  hLH := D.hLH
  hSign := D.hSign
  hSeriesTransport := D.hSeriesTransport
  hOperatorTransport := D.hOperatorTransport

/-- Apply the original same-character conclusion with both quotients constructed. -/
theorem prescribed_cover_clause
    (D : Input chi Hcommon Mcommon Rcommon Ecommon scommon)
    (f : ℕ) (hf : 0 < f)
    (hS2 : (Nat.card S).factorization 2 = 12 * f)
    (hM2 : (Nat.card D.M).factorization 2 ≤ 3 * f)
    (hfull : ∀ u : fullAmbient chi, ∃ n : S, ∃ z : D.B,
      u.val = MulAut.conj n * D.a z)
    (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V)
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho : OrdinaryIrreducibleCharacter cover.Carrier) (e : S ≃* cover.Carrier)
    (htrace : ∀ x, chi x = rho.character (e x))
    (Bout : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (hnil : Group.IsNilpotent Bout)
    (hB : Bout ≤ rho.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho
      (Bout.comap (outerAutomorphismMap cover.Carrier))) := by
  exact EvenDTrialityA1CubedQuotientSourceR55.prescribed_cover_clause
    D.toInput f hf hS2 hM2 hfull hBrauer
    simple cover rho e htrace Bout hnil hB

end Feit.EvenDTrialityA1CubedImageSourceR55
