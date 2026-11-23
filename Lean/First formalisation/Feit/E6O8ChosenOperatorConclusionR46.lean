import Feit.E6O8OriginalFromPairWordsR44
import Feit.E6O7OriginalOperatorCoordinatesR45

/-! Original E6 proper-Levi full conclusion on the ACTUAL fixed group.
The chosen Levi intersection equivalence and signed ordinary operator are
constructed by the retained native source-coordinate modules. The signed
bijection input is on the original fixed Levi and original chi; its literal
normal/pair coordinates are derived. Same-C normal-only BDR and ordinary
DL remain precisely stated on the SAME transported operator. No matched
pair, extension, selected lower character or final comparison is supplied.
The original pair words, geometric finite models, source applicability and
regular-vs-derived intersection conditions remain explicit. -/

noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8ChosenOperatorConclusionR46
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 CoprimeMultiplicitySourceGeometryR2
open E6O8StabilizerCoordinatesR44

variable (k : Type) [Field k] [IsAlgClosed k]
  {G : Grp (Over (Spec (CommRingCat.of k)))}
  (F : End G) [Finite (GroupSchemeFixedPointActionR8.fixedPoints k F)]
variable {V E O : Type} [Group V] [Finite V]
  [CommGroup E] [Finite E] [Group O] (rho : E →* MulAut V)
  (jN : (GroupSchemeFixedPointActionR8.fixedPoints k F) →* V) (cN : V →* MulAut (GroupSchemeFixedPointActionR8.fixedPoints k F)) (bN : E →* MulAut (GroupSchemeFixedPointActionR8.fixedPoints k F))
  (hjN : Function.Injective jN)
  (hcN : ∀ v n, jN (cN v n) = v * jN n * v⁻¹)
  (hbN : ∀ e n, jN (bN e n) = rho e (jN n)) (chi0 : Irr (GroupSchemeFixedPointActionR8.fixedPoints k F))
  (pi : MulAut (GroupSchemeFixedPointActionR8.fixedPoints k F) →* O) (hker : pi.ker = cN.range)
  (hsurj : Function.Surjective (pi.comp bN))
  (hc0 : ∀ v, pi (cN v) = 1) (hfaith : Function.Injective (pi.comp bN))
variable (P : Subgroup (V ⋊[rho] E)) (Gamma : Subgroup E) [Gamma.Normal]

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G) [Mono i]
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)
  (L : Subgroup V)
  (hgraphP : ∀ e ∈ Gamma, (SemidirectProduct.inr e : V ⋊[rho] E) ∈ P)
  (hinnerP : ∀ v : V, (SemidirectProduct.inl v : V ⋊[rho] E) ∈ P → v ∈ L)
  (leviRadical : L → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ l : L, i ≫ (I l.val).hom = (leviRadical l).hom ≫ i)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)
  (a : P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a) = ⊤)
  (Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (regularPoints : V →* (base k ⟶ Greg.X))
  (regularGraph : Gamma →* Aut Greg)
  (hgraph : ∀ g : Gamma, (graph g).hom ≫ ireg = ireg ≫ (regularGraph g).hom)
  (hgraphPoints : ∀ (g : Gamma) (v : V),
    GroupSchemeFixedPointActionR8.pointAut k (regularGraph g) (regularPoints v) =
      regularPoints (rho g.val v))
  (hscalarKernel : ∀ v : V, cN v = 1 →
    GroupSchemeImageNormalizerR8.innerHom k Greg (regularPoints v) = 1)
  (phi : E) (y : V) (hcoord : coordinates rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P a = (⟨y, phi⟩ : V ⋊[rho] E))
  (F0 : End G) (Freg : End Greg)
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
  k G rho (coordinates rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P) (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) ((Aut.toEnd G).comp I) (schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph) F0 phi (scheme_dictionary rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) hnatural (E6O8StabilizerSkewRelationsR44.actual_graph_naturality rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (E6O8StabilizerSkewRelationsR44.actual_field_graph_commutation rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G graph F0 hGraphComm) a y hcoord
local notation "hpower" => E6ProperLeviSupplementPowerR43.cyclic_kernel_skew_power
  k G rho (coordinates rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P) ((Aut.toEnd G).comp I) phi F0 F hnatural (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) (schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph) (scheme_dictionary rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) a y hcoord r horder hroot
local notation "inc" => productMap i (r + 1)
local notation "Phi" => skewEnd G ((schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (powerElement (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a)) psi (r + 1)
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
  (step : product U (r + 1) ⟶ J) (hstep : productMap i (r + 1) ≫ skewEnd G ((schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (powerElement (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a)) (((Aut.toEnd G).comp I) y * F0) (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G ((schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (powerElement (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a)) (((Aut.toEnd G).comp I) y * F0) (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
local notation "W" => intersectionQuotient k inc j hi hj hft hqc haff hQuotient
local notation "orbit" => canonicalOrbit k inc j hi hj hft hqc haff hQuotient Q T
local notation "ho" => canonicalOrbit_square k inc j hi hj hft hqc haff hQuotient Q T
local notation "X" => HomogeneousLangGeometryR8.geometry k inc j hi hj hft hqc haff hred
  hQuotient hOrbit Q T Phi step hstep
variable (eta : (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) →* (base k ⟶ G.X))
  (hF : ∀ n, eta n ≫ F.hom.hom = eta n)
  (heta : ∀ n : (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0), eta n ≫ ireg.hom.hom = regularPoints n.val.val.left)
local notation "hK" => E6O8OriginalKernelPointActionR44.original_kernel_point_action
  rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) (E6O8OriginalFullActorR44.normal_right jN cN rho bN hjN hcN hbN chi0) Gamma k G Greg ireg I graph hcompat regularPoints regularGraph
  hinner hgraph hgraphPoints eta heta
local notation "ha" => E6O8OriginalGeneratorPointActionR44.original_generator_point_action
  rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) (E6O8OriginalFullActorR44.normal_right jN cN rho bN hjN hcN hbN chi0) k G Greg ireg I regularPoints hinner F0 Freg phi hFreg hregularPoint
  eta heta a y hcoord
local notation "hNH" => subgroup_in_kernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) (E6O8OriginalFullActorR44.normal_right jN cN rho bN hjN hcN hbN chi0)
local notation "hiInner" => E6O8OriginalNormalInputsR44.original_normal_translation
  rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G Greg ireg I graph hcompat regularPoints hinner (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) eta heta (E6O8OriginalFullActorR44.normal_right jN cN rho bN hjN hcN hbN chi0)
local notation "hCH" => subgroup_in_kernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma
  (VirtualDiagonalCentralizer.centralizer (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)) ((fun z =>
  (E6O8OriginalFullActorR44.centralizer_coordinates jN cN rho bN hjN hcN hbN chi0 pi hc0 hfaith z).1))
local notation "hzero" => E6O8OriginalNormalInputsR44.original_scalar_from_regular
  rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G Greg ireg I graph hcompat regularPoints hinner
  (VirtualDiagonalCentralizer.centralizer (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)) ((fun z =>
  (E6O8OriginalFullActorR44.centralizer_coordinates jN cN rho bN hjN hcN hbN chi0 pi hc0 hfaith z).1)) ((fun z => hscalarKernel z.val.val.left
  (E6O8OriginalFullActorR44.centralizer_coordinates jN cN rho bN hjN hcN hbN chi0 pi hc0 hfaith z).2))
local notation "act" => ProperLeviRegularFiberActionR41.restrictedAction k i (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a (schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (radicalAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph)
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) le_rfl
local notation "normalAct" => ProperLeviRegularFiberActionR41.normalAction k i (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a (schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (radicalAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph)
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower ha hNH hiInner

variable
    (regularLevi : Subgroup V)
    (hfactor : ∀ v : V, ∃ n : (GroupSchemeFixedPointActionR8.fixedPoints k F), ∃ l ∈ regularLevi, v = jN n * l)
    (hregularP : regularLevi.map SemidirectProduct.inl ≤ P)
    (gammaWord fieldWord : V ⋊[rho] E)
    (hgammaWord : gammaWord ∈ P) (hfieldWord : fieldWord ∈ P)
    (himage : (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0).map
      SemidirectProduct.rightHom ≤ Subgroup.closure {gammaWord.right, fieldWord.right})
    (Dstar Sstar Qdual Qstar : Type) [Group Dstar] [Group Sstar] [Group Qdual] [Group Qstar]
    (qdual : E6O8DualNormalizerR44.normalPair rho P jN.range →* Qdual)
    (hqdual : qdual.ker = regularLevi.comap
      (E6O8DualNormalizerR44.normalPair rho P jN.range).subtype)
    (iDual : Dstar →* Sstar) (Lstar : Subgroup Dstar) (sDual : Sstar)
    (qstar : Dstar →* Qstar) (hqstar : qstar.ker = Lstar)
    (dual : Qdual →* Qstar) (hdualFaithful : Function.Injective dual)
    (hdualCentral : (Subgroup.centralizer ({sDual} : Set Sstar)).comap iDual ≤ Lstar)
    (hdualTransport : ∀ n : E6O8DualNormalizerR44.normalPair rho P jN.range, ∃ d : Dstar,
      dual (qdual n) = qstar d ∧ ∃ l : Lstar,
        iDual d * sDual * (iDual d)⁻¹ = iDual l.val * sDual * (iDual l.val)⁻¹)
    (hlowerProper : ((jN.range ⊓ regularLevi).map SemidirectProduct.inl) < (RegularSemilinearExtensionR8.special jN rho).range)
    (hcentralizerPair : Subgroup.centralizer
      ((RegularSemilinearExtensionR8.special jN rho).range : Set (V ⋊[rho] E)) ≤ P)

variable
  (Lchosen Lregular : Grp (Over (Spec (CommRingCat.of k))))
  (iChosen : Lchosen ⟶ G) [Mono iChosen.hom.hom]
  (iRegularLevi : Lregular ⟶ Greg)
  (FLchosen : End Lchosen) (hFLchosen : FLchosen ≫ iChosen = iChosen ≫ F)
  (hregularOriginal : ∀ n : GroupSchemeFixedPointActionR8.fixedPoints k F,
    regularPoints (jN n) = GroupSchemeNormTransportR12.pointMap k ireg n.val)
  (hRegularLeviImage : ∀ v, v ∈ regularLevi ↔ ∃ x : base k ⟶ Lregular.X,
    regularPoints v = GroupSchemeNormTransportR12.pointMap k iRegularLevi x)
  (hChosenIntersection : ∀ n : base k ⟶ G.X,
    (∃ x : base k ⟶ Lregular.X,
      GroupSchemeNormTransportR12.pointMap k ireg n = GroupSchemeNormTransportR12.pointMap k iRegularLevi x) ↔
    ∃ x : base k ⟶ Lchosen.X, n = GroupSchemeNormTransportR12.pointMap k iChosen x)
  (Rsource : (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (GroupSchemeFixedPointActionR8.fixedPoints k F → cyclotomicClosure))
  (sourceSeries : Set (Irr (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen)))

local notation "eChosen" => E6O7OriginalLowerCoordinatesR45.lowerEquiv
  k iChosen ireg iRegularLevi FLchosen F hFLchosen jN regularPoints hregularOriginal
  regularLevi hRegularLeviImage hChosenIntersection rho P
  (fun l hl => hregularP ⟨l, hl, rfl⟩) qdual hqdual iDual Lstar sDual qstar hqstar
  dual hdualFaithful hdualCentral hdualTransport cN bN hjN hcN hbN chi0
local notation "Ractual" => E6O7OriginalOperatorCoordinatesR45.originalOperator
  k iChosen ireg iRegularLevi FLchosen F hFLchosen jN regularPoints hregularOriginal
  regularLevi hRegularLeviImage hChosenIntersection rho P
  (fun l hl => hregularP ⟨l, hl, rfl⟩) qdual hqdual iDual Lstar sDual qstar hqstar
  dual hdualFaithful hdualCentral hdualTransport cN bN hjN hcN hbN chi0 Rsource
local notation "seriesActual" => { beta | VirtualFiberProduct.pullbackIrr eChosen beta ∈ sourceSeries }

local notation "finiteChosen" =>
  Finite.of_injective (FiniteModelFixedInclusionR12.fixedMap k iChosen FLchosen F hFLchosen)
    (FiniteModelFixedInclusionR12.fixedMap_injective k iChosen FLchosen F hFLchosen)
include hker hsurj hc0 hfaith hscalarKernel hinner hgraph hgraphPoints heta
  hfactor hgammaWord hfieldWord himage hlowerProper hcentralizerPair

/-- Actual original-group matched pair from the chosen-Levi signed source,
with its normal-actor version derived through the actual intersection. -/
theorem exists_original_realization
    (p : ℕ) [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p) (hInt : IntegerTraceInput C)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (ell : CoefficientPrime p)
    (s d : ℕ) :
    letI : Finite (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen) := finiteChosen
    ∀ (hSignedSource : ∃! theta : Irr (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen),
      theta ∈ sourceSeries ∧ ∀ n,
        chi0 n = ((-1 : cyclotomicClosure)^s * Rsource theta.closureValue n : ℂ))
    (hseries : ∀ (b : (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual →
      Irr.domainConjugate (conjugationAction (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) b) theta ∈ seriesActual)
    (hCovariance : ∀ (b : (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual → ∀ n : (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0),
      Ractual (Irr.domainConjugate (conjugationAction (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) b) theta).closureValue n =
        Ractual theta.closureValue (conjugationAction (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) b.val n))
    (hGalois : ∀ (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)),
        Ractual (fun m => tau (theta.closureValue m)) n = tau (Ractual theta.closureValue n))
    (D : CompactSupportEquivariantContextR9.Input k ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) × ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))))
    (hBDR : ∀ (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual →
      FiniteBimoduleContractionR8.contract
        (fun x : (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) × ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) => eulerTrace C X ell normalAct
          (x.1, intersectionEquiv (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) x.2)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * FiniteBimoduleContractionR8.contract
          (eulerTrace C D.source ell D.sourceAction) (theta : _ → ℂ) n)
    (hDL : ∀ (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf (P.subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual →
      FiniteBimoduleContractionR8.contract
        (eulerTrace C D.target ell D.targetAction) (theta : _ → ℂ) =
        fun n => (Ractual theta.closureValue n : ℂ))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G),
    ∃ theta : Irr (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen),
      theta ∈ sourceSeries ∧
      (∀ n, chi0 n = ((-1 : cyclotomicClosure)^s * Rsource theta.closureValue n : ℂ)) ∧
      ∃ Q : CyclotomicMatchedPairRealization (GroupSchemeFixedPointActionR8.fixedPoints k F)
        chi0.realization (SelectorStabilizerGeometryR2.automorphisms chi0),
        Q.pair.alpha.field = theta.field := by
  letI : Finite (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen) := finiteChosen
  intro hSignedSource hseries hCovariance hGalois D hBDR hDL hBrauer
  have hSignedActor := E6O7OriginalOperatorCoordinatesR45.original_signed_unique
    k iChosen ireg iRegularLevi FLchosen F hFLchosen jN regularPoints hregularOriginal
    regularLevi hRegularLeviImage hChosenIntersection rho P
    (fun l hl => hregularP ⟨l, hl, rfl⟩) qdual hqdual iDual Lstar sDual qstar hqstar
    dual hdualFaithful hdualCentral hdualTransport cN bN hjN hcN hbN chi0 Rsource
    sourceSeries s hSignedSource
  obtain ⟨beta, hbeta, hsigned, pair, hfield⟩ :=
    E6O8OriginalFromPairWordsR44.exists_original_realization
    (jN := jN)
    (cN := cN)
    (bN := bN)
    (hjN := hjN)
    (hcN := hcN)
    (hbN := hbN)
    (chi0 := chi0)
    (pi := pi)
    (hker := hker)
    (hsurj := hsurj)
    (hc0 := hc0)
    (hfaith := hfaith)
    (hscalarKernel := hscalarKernel)
    (rho := rho)
    (P := P)
    (Gamma := Gamma)
    (k := k)
    (i := i)
    (I := I)
    (graph := graph)
    (hcompat := hcompat)
    (L := L)
    (hgraphP := hgraphP)
    (hinnerP := hinnerP)
    (leviRadical := leviRadical)
    (graphRadical := graphRadical)
    (hLevi := hLevi)
    (hGraph := hGraph)
    (a := a)
    (r := r)
    (horder := horder)
    (hgen := hgen)
    (Greg := Greg)
    (ireg := ireg)
    (regularPoints := regularPoints)
    (regularGraph := regularGraph)
    (hgraph := hgraph)
    (hgraphPoints := hgraphPoints)
    (phi := phi)
    (y := y)
    (hcoord := hcoord)
    (F0 := F0)
    (F := F)
    (Freg := Freg)
    (hinner := hinner)
    (hFreg := hFreg)
    (hregularPoint := hregularPoint)
    (hGraphComm := hGraphComm)
    (hroot := hroot)
    (j := j)
    (hi := hi)
    (hft := hft)
    (hqc := hqc)
    (haff := haff)
    (hred := hred)
    (hQuotient := hQuotient)
    (hOrbit := hOrbit)
    (Q := Q)
    (T := T)
    (step := step)
    (hstep := hstep)
    (hImage := hImage)
    (eta := eta)
    (hF := hF)
    (heta := heta)
    (p := p)
    (hp := hp)
    (C := C)
    (hInt := hInt)
    (hSupport := hSupport)
    (hIso := hIso)
    (ell := ell)
    (regularLevi := regularLevi) (hfactor := hfactor) (hregularP := hregularP)
    (gammaWord := gammaWord) (fieldWord := fieldWord)
    (hgammaWord := hgammaWord) (hfieldWord := hfieldWord) (himage := himage)
    (qdual := qdual) (hqdual := hqdual) (iDual := iDual) (Lstar := Lstar) (sDual := sDual)
    (qstar := qstar) (hqstar := hqstar) (dual := dual)
    (hdualFaithful := hdualFaithful) (hdualCentral := hdualCentral)
    (hdualTransport := hdualTransport) (hlowerProper := hlowerProper)
    (hcentralizerPair := hcentralizerPair)
    (R := Ractual)
    (series := seriesActual)
    (s := s)
    (d := d)
    (hSigned := hSignedActor)
    (hseries := hseries)
    (hCovariance := hCovariance)
    (hGalois := hGalois)
    (D := D)
    (hBDR := hBDR)
    (hDL := hDL)
    (hBrauer := hBrauer)


  refine ⟨VirtualFiberProduct.pullbackIrr eChosen beta, hbeta, ?_, pair, ?_⟩
  · intro n
    have hn := hsigned (E6O8OriginalFullActorR44.normalEquiv jN cN rho bN hjN hcN hbN chi0 n)
    have hcoeff : (fun m => beta.closureValue (eChosen m)) =
        (VirtualFiberProduct.pullbackIrr eChosen beta).closureValue := by
      funext m
      apply Subtype.ext
      simp only [Irr.closureValue_coe, VirtualFiberProduct.pullbackIrr_apply]
    change E6O8OriginalCharacterAttachmentR44.normalCharacter jN cN rho bN hjN hcN hbN chi0
      (E6O8OriginalFullActorR44.normalEquiv jN cN rho bN hjN hcN hbN chi0 n) =
      ((-1 : cyclotomicClosure)^s * Rsource (fun m => beta.closureValue (eChosen m))
        ((E6O8OriginalFullActorR44.normalEquiv jN cN rho bN hjN hcN hbN chi0).symm
          (E6O8OriginalFullActorR44.normalEquiv jN cN rho bN hjN hcN hbN chi0 n)) : ℂ) at hn
    simpa only [E6O8OriginalCharacterAttachmentR44.normalCharacter_apply,
      MulEquiv.symm_apply_apply, hcoeff] using hn
  · exact hfield.trans (VirtualCentralizer.pullbackIrr_field eChosen beta).symm

end Feit.E6O8ChosenOperatorConclusionR46
