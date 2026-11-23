import Feit.E6O8StabilizerMatchedR44
import Feit.E6O8OriginalNormalInputsR44
import Feit.E6O8OriginalGeneratorPointActionR44

/-! Original O8 actor inputs consumed on the SAME A, N and regular embedding.
The kernel and quotient-generator point actions, literal normal translation,
and full-centralizer kernel/trivial-action clauses are DERIVED here from
their native coordinate/regular-scheme producers. None is a premise of this
matched conclusion. The full scalar centralizer is retained. Its regular
SCHEME centrality remains a precise source input; pointwise centrality does
not replace it. Original Levi/radical recognition, regular/graph squares,
the same-C normal-only BDR/projection/DL inputs, signed series and original
full chi-stabilizer identification remain the documented application boundary.
No full-family completion follows merely from invariance under arbitrary A. -/

noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8OriginalActorMatchedR44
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
  (hNright : ∀ n : N, n.val.val.right = 1)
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
  (regularGraph : Gamma →* Aut Greg)
  (hgraph : ∀ g : Gamma, (graph g).hom ≫ ireg = ireg ≫ (regularGraph g).hom)
  (hgraphPoints : ∀ (g : Gamma) (v : V),
    GroupSchemeFixedPointActionR8.pointAut k (regularGraph g) (regularPoints v) =
      regularPoints (rho g.val v))
  (hCright : ∀ c : VirtualDiagonalCentralizer.centralizer N, c.val.val.right = 1)
  (hCregular : ∀ c : VirtualDiagonalCentralizer.centralizer N,
    GroupSchemeImageNormalizerR8.innerHom k Greg (regularPoints c.val.val.left) = 1)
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
  (heta : ∀ n : N, eta n ≫ ireg.hom.hom = regularPoints n.val.val.left)
local notation "hK" => E6O8OriginalKernelPointActionR44.original_kernel_point_action
  rho A P N hNright Gamma k G Greg ireg I graph hcompat regularPoints regularGraph
  hinner hgraph hgraphPoints eta heta
local notation "ha" => E6O8OriginalGeneratorPointActionR44.original_generator_point_action
  rho A P N hNright k G Greg ireg I regularPoints hinner F0 Freg phi hFreg hregularPoint
  eta heta a y hcoord
local notation "hNH" => subgroup_in_kernel rho A P Gamma N hNright
local notation "hiInner" => E6O8OriginalNormalInputsR44.original_normal_translation
  rho A P Gamma k G Greg ireg I graph hcompat regularPoints hinner N eta heta hNright
local notation "hCH" => subgroup_in_kernel rho A P Gamma
  (VirtualDiagonalCentralizer.centralizer N) hCright
local notation "hzero" => E6O8OriginalNormalInputsR44.original_scalar_from_regular
  rho A P Gamma k G Greg ireg I graph hcompat regularPoints hinner
  (VirtualDiagonalCentralizer.centralizer N) hCright hCregular
local notation "act" => ProperLeviRegularFiberActionR41.restrictedAction k i N (P.subgroupOf A) (fieldKernel rho A P Gamma) a (schemeAction rho A P Gamma k G I graph hcompat) (radicalAction rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph)
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha (P.subgroupOf A) le_rfl
local notation "normalAct" => ProperLeviRegularFiberActionR41.normalAction k i N (P.subgroupOf A) (fieldKernel rho A P Gamma) a (schemeAction rho A P Gamma k G I graph hcompat) (radicalAction rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho A P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph)
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower ha hNH hiInner

include hNright hCright hCregular hinner hgraph hgraphPoints heta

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
  exact E6O8StabilizerMatchedR44.exists_original_realization
    rho A P Gamma k i N I graph hcompat L hgraphP hinnerP leviRadical graphRadical
    hLevi hGraph a r horder hgen Greg ireg regularPoints phi y hcoord F0 F Freg
    hinner hFreg hregularPoint hGraphComm hroot j hi hft hqc haff hred hQuotient hOrbit
    Q T step hstep hImage eta hF hK ha hNH hiInner hCH hzero
    p hp C hInt hSupport hIso ell hcover hproper hC chi hinv
    R series s d hSigned hseries hCovariance hGalois D hBDR hDL hBrauer

end Feit.E6O8OriginalActorMatchedR44
