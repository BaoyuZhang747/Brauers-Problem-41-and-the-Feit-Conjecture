import Feit.E6O8RawComparisonMatchedR44
import Feit.E6O8StabilizerSkewRelationsR44

/-! The matched conclusion on the ORIGINAL character stabilizer A, using
the actual field kernel and constructed O8 scheme/radical action.
All actor objects are fixed here to P.subgroupOf A and its literal kernel;
no abstract K, hkernel, graph-naturality or radical-action premise is left.
The same-C normal-only BDR/projection/DL input is consumed by the retained
raw comparison endpoint. The original selected Levi, route stability,
geometric recognition and precise published dictionaries remain explicit.
The regular pair membership premise has its native producer in
E6O8DualNormalizerR44 plus E6O8RegularNormalizerR44; it is not recited as a
published whole original conclusion. No whole-family closure is claimed. -/

noncomputable section
set_option Elab.async false
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8StabilizerMatchedR44
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 CoprimeMultiplicitySourceGeometryR2
open E6O8StabilizerCoordinatesR44

variable {V E : Type} [Group V] [CommGroup E] (rho : E →* MulAut V)
  (A P : Subgroup (V ⋊[rho] E)) [Finite A] (Gamma : Subgroup E) [Gamma.Normal]
  (k : Type) [Field k] [IsAlgClosed k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U G J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G) [Mono i]
  (N : Subgroup A) [N.Normal]
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)
  (L : Subgroup V)
  (hgraphP : ∀ e ∈ Gamma, (SemidirectProduct.inr e : V ⋊[rho] E) ∈ P)
  (hinnerP : ∀ v : V, (SemidirectProduct.inl v : V ⋊[rho] E) ∈ P → v ∈ L)
  (leviRadical : L → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ l : L, i ≫ (I l.val).hom = (leviRadical l).hom ≫ i)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)
  (a : P.subgroupOf A) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' (fieldKernel rho A P Gamma) a) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' (fieldKernel rho A P Gamma) a) = ⊤)
  (Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (regularPoints : V →* (base k ⟶ Greg.X))
  (phi : E) (y : V) (hcoord : coordinates rho A P a = (⟨y, phi⟩ : V ⋊[rho] E))
  (F0 F : End G) (Freg : End Greg)
  (hinner : ∀ v : V, ((Aut.toEnd G).comp I) v ≫ ireg =
    ireg ≫ GroupSchemeInnerEndR12.innerEnd k Greg (regularPoints v))
  (hFreg : F0 ≫ ireg = ireg ≫ Freg)
  (hregularPoint : ∀ v : V, GroupSchemeFixedPointActionR8.pointEnd k Freg (regularPoints v) =
    regularPoints (rho phi v))
  (hGraphComm : ∀ g : Gamma, F0 * (Aut.toEnd G) (graph g) = (Aut.toEnd G) (graph g) * F0)
  (hroot : F0 ^ (r + 1) = E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph
    (phi ^ (r + 1)) * F)
local notation "psi" => ((Aut.toEnd G).comp I) y * F0
local notation "hnatural" => E6ProperLeviRegularSchemePowerR43.regular_conjugation_natural
  k G Greg ireg rho regularPoints ((Aut.toEnd G).comp I) phi F0 Freg hinner hFreg hregularPoint
local notation "hpsi" => E6ProperLeviKernelCovarianceR43.scheme_kernel_covariance
  k G rho (coordinates rho A P) (fieldKernel rho A P Gamma) ((Aut.toEnd G).comp I) (schemeAction rho A P Gamma k G I graph hcompat) (E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph) F0 phi (scheme_dictionary rho A P Gamma k G I graph hcompat) hnatural (E6O8StabilizerSkewRelationsR44.actual_graph_naturality rho A P Gamma k G I graph hcompat) (E6O8StabilizerSkewRelationsR44.actual_field_graph_commutation rho A P Gamma k G graph F0 hGraphComm) a y hcoord
local notation "hpower" => E6ProperLeviSupplementPowerR43.cyclic_kernel_skew_power
  k G rho (coordinates rho A P) ((Aut.toEnd G).comp I) phi F0 F hnatural (fieldKernel rho A P Gamma) (schemeAction rho A P Gamma k G I graph hcompat) (E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph) (scheme_dictionary rho A P Gamma k G I graph hcompat) a y hcoord r horder hroot
local notation "inc" => productMap i (r + 1)
local notation "Phi" => skewEnd G ((schemeAction rho A P Gamma k G I graph hcompat) (powerElement (fieldKernel rho A P Gamma) a)) psi (r + 1)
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
  (step : product U (r + 1) ⟶ J) (hstep : productMap i (r + 1) ≫ skewEnd G ((schemeAction rho A P Gamma k G I graph hcompat) (powerElement (fieldKernel rho A P Gamma) a)) (((Aut.toEnd G).comp I) y * F0) (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G ((schemeAction rho A P Gamma k G I graph hcompat) (powerElement (fieldKernel rho A P Gamma) a)) (((Aut.toEnd G).comp I) y * F0) (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
local notation "W" => intersectionQuotient k inc j hi hj hft hqc haff hQuotient
local notation "orbit" => canonicalOrbit k inc j hi hj hft hqc haff hQuotient Q T
local notation "ho" => canonicalOrbit_square k inc j hi hj hft hqc haff hQuotient Q T
local notation "X" => HomogeneousLangGeometryR8.geometry k inc j hi hj hft hqc haff hred
  hQuotient hOrbit Q T Phi step hstep
variable (eta : N →* (base k ⟶ G.X))
  (hF : ∀ n, eta n ≫ F.hom.hom = eta n)
  (hK : ∀ (h : (fieldKernel rho A P Gamma)) n, eta n ≫ ((schemeAction rho A P Gamma k G I graph hcompat) h).hom.hom.hom = eta (SkewLeviFiberProduct.action N (P.subgroupOf A) h n))
  (ha : ∀ n, eta n ≫ (((Aut.toEnd G).comp I) y * F0).hom.hom = eta (SkewLeviFiberProduct.action N (P.subgroupOf A) a n))
  (hNH : N.subgroupOf (P.subgroupOf A) ≤ (fieldKernel rho A P Gamma))
  (hiInner : ∀ m : (N ⊓ (P.subgroupOf A) : Subgroup A),
    ((schemeAction rho A P Gamma k G I graph hcompat) (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N (P.subgroupOf A) (fieldKernel rho A P Gamma) hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N (P.subgroupOf A) m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N (P.subgroupOf A) m)))
  (hCH : (VirtualDiagonalCentralizer.centralizer N).subgroupOf (P.subgroupOf A) ≤ (fieldKernel rho A P Gamma))
  (hzero : ∀ m : (VirtualDiagonalCentralizer.centralizer N ⊓ (P.subgroupOf A) : Subgroup A),
    (schemeAction rho A P Gamma k G I graph hcompat) (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH
      (VirtualDiagonalCentralizer.centralizer N) (P.subgroupOf A) (fieldKernel rho A P Gamma) hCH m) = 1)
local notation "act" => ProperLeviRegularFiberActionR41.restrictedAction k i N (P.subgroupOf A) (fieldKernel rho A P Gamma) a (schemeAction rho A P Gamma k G I graph hcompat) (radicalAction rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph)
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha (P.subgroupOf A) le_rfl
local notation "normalAct" => ProperLeviRegularFiberActionR41.normalAction k i N (P.subgroupOf A) (fieldKernel rho A P Gamma) a (schemeAction rho A P Gamma k G I graph hcompat) (radicalAction rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph)
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower ha hNH hiInner

include hNH hiInner hCH hzero hK

/-- Same-C published normal-only BDR and actual Frobenius projection give
the original matched relation; the final comparison is derived here. -/
theorem exists_original_realization
    (p : ℕ) [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (ell : CoefficientPrime p)
    (hcover : N ⊔ (P.subgroupOf A) = ⊤) (hproper : N ⊓ (P.subgroupOf A) < N)
    (hC : Subgroup.centralizer (N : Set A) ≤ (P.subgroupOf A))
    (chi : Irr N) (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (R : (N.subgroupOf (P.subgroupOf A) → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf (P.subgroupOf A)))) (s d : ℕ)
    (hSigned : ∃! theta : Irr (N.subgroupOf (P.subgroupOf A)), theta ∈ series ∧
      ∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hseries : ∀ (b : (P.subgroupOf A)) (theta : Irr (N.subgroupOf (P.subgroupOf A))), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf (P.subgroupOf A)) b) theta ∈ series)
    (hCovariance : ∀ (b : (P.subgroupOf A)) (theta : Irr (N.subgroupOf (P.subgroupOf A))), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf (P.subgroupOf A)) b) theta).closureValue n =
        R theta.closureValue (conjugationAction N b.val n))
    (hGalois : ∀ (theta : Irr (N.subgroupOf (P.subgroupOf A))), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
    (D : CompactSupportEquivariantContextR9.Input k (N × N.subgroupOf (P.subgroupOf A)))
    (hBDR : ∀ (theta : Irr (N.subgroupOf (P.subgroupOf A))), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x : N × N.subgroupOf (P.subgroupOf A) => eulerTrace C X ell normalAct
          (x.1, intersectionEquiv N (P.subgroupOf A) x.2)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * FiniteBimoduleContractionR8.contract
          (eulerTrace C D.source ell D.sourceAction) (theta : _ → ℂ) n)
    (hDL : ∀ (theta : Irr (N.subgroupOf (P.subgroupOf A))), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (eulerTrace C D.target ell D.targetAction) (theta : _ → ℂ) =
        fun n => (R theta.closureValue n : ℂ))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ theta : Irr (N.subgroupOf (P.subgroupOf A)), theta ∈ series ∧
      (∀ n, chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      ∃ D : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N),
        D.pair.alpha.field = theta.field := by
  exact E6O8RawComparisonMatchedR44.exists_original_realization
    k i N (P.subgroupOf A) (fieldKernel rho A P Gamma) a (schemeAction rho A P Gamma k G I graph hcompat) (radicalAction rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) r horder hgen rho (coordinates rho A P) Greg ireg regularPoints ((Aut.toEnd G).comp I)
    phi y hcoord F0 F Freg (E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph) hinner hFreg hregularPoint (scheme_dictionary rho A P Gamma k G I graph hcompat) (E6O8StabilizerSkewRelationsR44.actual_graph_naturality rho A P Gamma k G I graph hcompat) (E6O8StabilizerSkewRelationsR44.actual_field_graph_commutation rho A P Gamma k G graph F0 hGraphComm) hroot
    j hi hft hqc haff hred hQuotient hOrbit Q T step hstep hImage eta hF
    hK ha hNH hiInner hCH hzero p hp C hInt hSupport hIso ell hcover hproper hC chi hinv
    R series s d hSigned hseries hCovariance hGalois D hBDR hDL hBrauer

end Feit.E6O8StabilizerMatchedR44
