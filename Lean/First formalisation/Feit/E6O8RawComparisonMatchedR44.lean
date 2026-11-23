import Feit.E6ProperLeviActualKernelMatchedR43
import Feit.ProperLeviFrobeniusComparisonR35

/-! Original O8 ordinary-to-skew source connection on the SAME constructed
normal action and compact-support theory C. The normal-only BDR shift,
an actual equivariant Frobenius projection, and the ordinary DL definition
derive the comparison used by the retained original matched endpoint.
No comparison on the full actor group is a cited premise. The geometry,
selected series and actor data retain the precise original-route obligations;
this theorem does not declare those dictionaries inhabited. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8RawComparisonMatchedR44
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 CoprimeMultiplicitySourceGeometryR2

variable (k : Type) [Field k] [IsAlgClosed k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U G J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
  {A : Type} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
  (H : Subgroup B) [H.Normal] (a : B) (K : H →* Aut G) (sU : H → Aut U)
  (hsU : ∀ h, i ≫ (K h).hom = (sU h).hom ≫ i) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' H a) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
variable {V E : Type} [Group V] [CommGroup E]
  (rho : E →* MulAut V) (coord : B →* V ⋊[rho] E)
  (Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (regularPoints : V →* (base k ⟶ Greg.X)) (inner : V →* End G)
  (phi : E) (y : V) (hcoord : coord a = (⟨y, phi⟩ : V ⋊[rho] E))
  (F0 F : End G) (Freg : End Greg) (graphPart : E → End G)
  (hinner : ∀ v : V, inner v ≫ ireg = ireg ≫ GroupSchemeInnerEndR12.innerEnd k Greg (regularPoints v))
  (hFreg : F0 ≫ ireg = ireg ≫ Freg)
  (hregularPoint : ∀ v : V,
    GroupSchemeFixedPointActionR8.pointEnd k Freg (regularPoints v) = regularPoints (rho phi v))
  (hkernel : ∀ h : H, (K h).hom = inner (coord h.val).left * graphPart (coord h.val).right)
  (hgraph : ∀ (h : H) (v : V), graphPart (coord h.val).right * inner v =
    inner (rho (coord h.val).right v) * graphPart (coord h.val).right)
  (hcomm : ∀ h : H, F0 * graphPart (coord h.val).right = graphPart (coord h.val).right * F0)
  (hroot : F0 ^ (r + 1) = graphPart (phi ^ (r + 1)) * F)
local notation "psi" => inner y * F0
local notation "hnatural" => E6ProperLeviRegularSchemePowerR43.regular_conjugation_natural
  k G Greg ireg rho regularPoints inner phi F0 Freg hinner hFreg hregularPoint
local notation "hpsi" => E6ProperLeviKernelCovarianceR43.scheme_kernel_covariance
  k G rho coord H inner K graphPart F0 phi hkernel hnatural hgraph hcomm a y hcoord
local notation "hpower" => E6ProperLeviSupplementPowerR43.cyclic_kernel_skew_power
  k G rho coord inner phi F0 F hnatural H K graphPart hkernel a y hcoord r horder hroot
local notation "inc" => productMap i (r + 1)
local notation "Phi" => skewEnd G (K (powerElement H a)) psi (r + 1)
variable (j : J ⟶ product G (r + 1))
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
  (step : product U (r + 1) ⟶ J) (hstep : productMap i (r + 1) ≫ skewEnd G (K (powerElement H a)) (inner y * F0) (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G (K (powerElement H a)) (inner y * F0) (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
local notation "W" => intersectionQuotient k inc j hi hj hft hqc haff hQuotient
local notation "orbit" => canonicalOrbit k inc j hi hj hft hqc haff hQuotient Q T
local notation "ho" => canonicalOrbit_square k inc j hi hj hft hqc haff hQuotient Q T
local notation "X" => HomogeneousLangGeometryR8.geometry k inc j hi hj hft hqc haff hred
  hQuotient hOrbit Q T Phi step hstep
variable (eta : N →* (base k ⟶ G.X))
  (hF : ∀ n, eta n ≫ F.hom.hom = eta n)
  (hK : ∀ (h : H) n, eta n ≫ (K h).hom.hom.hom = eta (SkewLeviFiberProduct.action N B h n))
  (ha : ∀ n, eta n ≫ (inner y * F0).hom.hom = eta (SkewLeviFiberProduct.action N B a n))
  (hNH : N.subgroupOf B ≤ H)
  (hiInner : ∀ m : (N ⊓ B : Subgroup A),
    (K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N B H hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B m)))
  (hCH : (VirtualDiagonalCentralizer.centralizer N).subgroupOf B ≤ H)
  (hzero : ∀ m : (VirtualDiagonalCentralizer.centralizer N ⊓ B : Subgroup A),
    K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH
      (VirtualDiagonalCentralizer.centralizer N) B H hCH m) = 1)
local notation "act" => ProperLeviRegularFiberActionR41.restrictedAction k i N B H a K sU hsU
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha B le_rfl
local notation "normalAct" => ProperLeviRegularFiberActionR41.normalAction k i N B H a K sU hsU
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower ha hNH hiInner

include hNH hiInner hCH hzero hK

/-- Same-C published normal-only BDR and actual Frobenius projection give
the original matched relation; the final comparison is derived here. -/
theorem exists_original_realization
    (p : ℕ) [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (ell : CoefficientPrime p)
    (hcover : N ⊔ B = ⊤) (hproper : N ⊓ B < N)
    (hC : Subgroup.centralizer (N : Set A) ≤ B)
    (chi : Irr N) (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (R : (N.subgroupOf B → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf B))) (s d : ℕ)
    (hSigned : ∃! theta : Irr (N.subgroupOf B), theta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hseries : ∀ (b : B) (theta : Irr (N.subgroupOf B)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf B) b) theta ∈ series)
    (hCovariance : ∀ (b : B) (theta : Irr (N.subgroupOf B)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf B) b) theta).closureValue n =
        R theta.closureValue (conjugationAction N b.val n))
    (hGalois : ∀ (theta : Irr (N.subgroupOf B)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
    (D : CompactSupportEquivariantContextR9.Input k (N × N.subgroupOf B))
    (hBDR : ∀ (theta : Irr (N.subgroupOf B)), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x : N × N.subgroupOf B => eulerTrace C X ell normalAct
          (x.1, intersectionEquiv N B x.2)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * FiniteBimoduleContractionR8.contract
          (eulerTrace C D.source ell D.sourceAction) (theta : _ → ℂ) n)
    (hDL : ∀ (theta : Irr (N.subgroupOf B)), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (eulerTrace C D.target ell D.targetAction) (theta : _ → ℂ) =
        fun n => (R theta.closureValue n : ℂ))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ theta : Irr (N.subgroupOf B), theta ∈ series ∧
      (∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      ∃ D : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N),
        D.pair.alpha.field = theta.field := by
  have hComparison := ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
    hp C hSupport hIso ell X normalAct
    ((MonoidHom.id N).prodMap (intersectionEquiv N B).toMonoidHom)
    D R series d hBDR hDL
  exact E6ProperLeviActualKernelMatchedR43.exists_original_realization
    k i N B H a K sU hsU r horder hgen rho coord Greg ireg regularPoints inner
    phi y hcoord F0 F Freg graphPart hinner hFreg hregularPoint hkernel hgraph hcomm hroot
    j hi hft hqc haff hred hQuotient hOrbit Q T step hstep hImage eta hF
    hK ha hNH hiInner hCH hzero p hp C hInt ell hcover hproper hC chi hinv
    R series s d hSigned hseries hCovariance hGalois hComparison hBrauer

end Feit.E6O8RawComparisonMatchedR44
