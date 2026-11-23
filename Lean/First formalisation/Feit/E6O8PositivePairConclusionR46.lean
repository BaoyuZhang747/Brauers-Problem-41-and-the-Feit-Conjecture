import Feit.E6O8ChosenOperatorConclusionR46
import Feit.E6O7PositiveParameterPairR46

/-! Original E6 matched conclusion on the SAME algebraic whole-series pair.
The field/graph words are derived by the positive-parameter producer from
the original h/v, selected Levi, source parameter equations and universal
series covariance. P is definitionally that pair, and the signed ordinary
operator is on its SAME chosen fixed Levi and SAME parameter series.
The two distinguished word-membership arguments are derived, and no
selected lower character is an input. The inherited hgraphP assumption
for every element of the chosen graph subgroup remains explicit, as do
normal-only same-C BDR and ordinary DL at the exact parent source scope.
-/

noncomputable section
set_option Elab.async false
set_option maxErrors 5
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8PositivePairConclusionR46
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

open GroupSchemeFixedPointActionR8 GroupSchemeNormTransportR12
open E6O7AlgebraicSeriesPairR45 E6O7SemilinearRepresentativesR45
open RegularSemilinearExtensionR8

variable {Labels Tdual TD : Type} [Group Tdual] [Group TD]
  [MulAction (Extension rho) Labels]
  (I : V →* Aut G) (positive : E → End G)
  (Dlevi : LeviImages k G (X := Labels)) (xlevi : Labels)
  (hLeviImages : ∀ (u : Extension rho) z,
    (Dlevi.inclusion (u • z)).hom.hom.left.ker =
      (Dlevi.inclusion z ≫ representative k G rho I positive u).hom.hom.left.ker)
  (Greg : Grp (Over (Spec (CommRingCat.of k))))
  (ireg : G ⟶ Greg) [Mono ireg.hom.hom]
  (regularPoints : V →* (base k ⟶ Greg.X))
  (projection : (base k ⟶ Greg.X) →* Tdual)
  (qOriginal : (base k ⟶ G.X) →* Tdual)
  (hqOriginal : ∀ u, projection (pointMap k ireg u) = qOriginal u)
  (hprojectionKernel : projection.ker ≤ (GroupSchemeImageNormalizerR8.innerHom k Greg).ker)
  (hinnerOriginal : ∀ v, (I v).hom ≫ ireg =
    ireg ≫ (GroupSchemeImageNormalizerR8.innerHom k Greg (regularPoints v)).hom)
  (phiPositive : End G) (gammaPositive : Aut G) (weylPoint langPoint : base k ⟶ G.X)
  (hgraphLang : pointAut k gammaPositive langPoint = langPoint)
  (vField : V)
  (hregularCorrection : projection (regularPoints vField) = qOriginal
    (E6O7OriginalFieldCorrectionR44.correction k G phiPositive weylPoint langPoint))
  (eField eGraph : E) (hpositiveField : positive eField = phiPositive)
  (hpositiveGraph : positive eGraph = gammaPositive.hom)
  (iBefore : Dlevi.group xlevi ⟶ G)
  (psiChosen : End (Dlevi.group xlevi)) (gammaChosen : Aut (Dlevi.group xlevi))
  (hchosen : Dlevi.inclusion xlevi = iBefore ≫
    (GroupSchemeImageNormalizerR8.innerHom k G langPoint).hom)
  (hpositiveLevi : iBefore ≫
    (GroupSchemeInnerEndR12.innerEnd k G weylPoint⁻¹ * phiPositive) = psiChosen ≫ iBefore)
  (hgraphLevi : iBefore ≫ gammaPositive.hom = gammaChosen.hom ≫ iBefore)
  (hchosenDominant : IsDominant psiChosen.hom.hom.left)
  (hchosenReduced : IsReduced (Dlevi.group xlevi).X.left)
  [Mono (Dlevi.inclusion xlevi).hom.hom]
  (FLchosen : End (Dlevi.group xlevi))
  (hFLchosen : FLchosen ≫ Dlevi.inclusion xlevi = Dlevi.inclusion xlevi ≫ F)
  (hIF : ∀ v, (I v).hom ≫ F = F ≫ (I v).hom)
  (hpositiveF : ∀ e, positive e ≫ F = F ≫ positive e)
  (hregularFixedPoint : ∀ v n, (cN v n).val = pointAut k (I v) n.val)
  (hpositiveFixedPoint : ∀ e n, (bN e n).val = pointEnd k (positive e) n.val)
local notation "positiveLower" => E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)
variable (FD : TD →* TD)
  (seriesSource : TD → Set (Irr (fixedPoints k FLchosen)))
  (dualAction : MulAction.stabilizer (Extension rho) xlevi → TD → TD)
  (hseriesCovariance : ∀ u t xi, xi ∈ seriesSource t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
      (representative_commutes k G rho I positive F hIF hpositiveF)
      (action jN cN rho bN hjN hcN hbN)
      (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
        hregularFixedPoint hpositiveFixedPoint) u) xi ∈ seriesSource (dualAction u t))
  (hseriesRational : ∀ z, FD z = z → ∀ t,
    seriesSource (z * t * z⁻¹) = seriesSource t)
  (sourceField dualField dualGraph : TD →* TD) (gParameter sParameter : TD)
  (hdualConjugated : ∀ u, dualField (gParameter * u * gParameter⁻¹) =
    gParameter * sourceField u * gParameter⁻¹)
  (hsourceParameter : sourceField sParameter = sParameter)
  (hdualGraphG : dualGraph gParameter = gParameter)
  (hdualGraphS : dualGraph sParameter = sParameter)
  (hdualField : ∀ ha : (⟨vField,eField⟩ : Extension rho) ∈
      MulAction.stabilizer (Extension rho) xlevi, ∀ u,
    dualAction ⟨(⟨vField,eField⟩ : Extension rho), ha⟩ u = dualField u)
  (hdualGraph : ∀ ha : (SemidirectProduct.inr eGraph : Extension rho) ∈
      MulAction.stabilizer (Extension rho) xlevi, ∀ u,
    dualAction ⟨(SemidirectProduct.inr eGraph : Extension rho), ha⟩ u = dualGraph u)
local notation "sourceSeries" => seriesSource (gParameter * sParameter * gParameter⁻¹)
local notation "P" => pairStabilizer xlevi positiveLower sourceSeries
local notation "gammaWord" => (SemidirectProduct.inr eGraph : V ⋊[rho] E)
local notation "fieldWord" => (⟨vField,eField⟩ : V ⋊[rho] E)
variable (Gamma : Subgroup E) [Gamma.Normal]


local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G) [Mono i]
  (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)
  (L : Subgroup V)
  (hgraphP : ∀ e ∈ Gamma, (SemidirectProduct.inr e : V ⋊[rho] E) ∈ (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))))
  (hinnerP : ∀ v : V, (SemidirectProduct.inl v : V ⋊[rho] E) ∈ (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) → v ∈ L)
  (leviRadical : L → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ l : L, i ≫ (I l.val).hom = (leviRadical l).hom ≫ i)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)
  (a : (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) Gamma) a) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) Gamma) a) = ⊤)
  (regularGraph : Gamma →* Aut Greg)
  (hgraph : ∀ g : Gamma, (graph g).hom ≫ ireg = ireg ≫ (regularGraph g).hom)
  (hgraphPoints : ∀ (g : Gamma) (v : V),
    GroupSchemeFixedPointActionR8.pointAut k (regularGraph g) (regularPoints v) =
      regularPoints (rho g.val v))
  (hscalarKernel : ∀ v : V, cN v = 1 →
    GroupSchemeImageNormalizerR8.innerHom k Greg (regularPoints v) = 1)
  (phi : E) (y : V) (hcoord : coordinates rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) a = (⟨y, phi⟩ : V ⋊[rho] E))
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
  (step : product U (r + 1) ⟶ J) (hstep : productMap i (r + 1) ≫ skewEnd G ((schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) Gamma k G I graph hcompat) (powerElement (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) Gamma) a)) (((Aut.toEnd G).comp I) y * F0) (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫ skewEnd G ((schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) Gamma k G I graph hcompat) (powerElement (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) Gamma) a)) (((Aut.toEnd G).comp I) y * F0) (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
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
local notation "act" => ProperLeviRegularFiberActionR41.restrictedAction k i (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) ((P).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a (schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (radicalAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph)
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower hK ha ((P).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) le_rfl
local notation "normalAct" => ProperLeviRegularFiberActionR41.normalAction k i (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) ((P).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) (fieldKernel rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma) a (schemeAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat) (radicalAction rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph) (radical_square rho (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0) P Gamma k G I graph hcompat L hgraphP hinnerP i leviRadical graphRadical hLevi hGraph)
  r horder hgen psi hpsi j Q T W orbit ho step hstep hImage eta F hF hpower ha hNH hiInner

/- The exact original normal-pair trace is typed once in its own declaration.
It retains the same C, coefficient prime, original geometry and actual action. -/
private def originalNormalTrace (p : ℕ) (C : PublishedCompactSupport k p)
    (ell : CoefficientPrime p) :
    (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) × ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) → ℂ :=
  (fun x : (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) × ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) => eulerTrace C X ell (normalAct : ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) × ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) ⊓ ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) : Subgroup (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) →* Aut (X).obj)
          (x.1, intersectionEquiv (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)) x.2))


variable
    (regularLevi : Subgroup V)
    (hfactor : ∀ v : V, ∃ n : (GroupSchemeFixedPointActionR8.fixedPoints k F), ∃ l ∈ regularLevi, v = jN n * l)
    (hregularP : regularLevi.map SemidirectProduct.inl ≤ (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))))
    (himage : (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0).map
      SemidirectProduct.rightHom ≤ Subgroup.closure {((SemidirectProduct.inr eGraph : V ⋊[rho] E)).right, ((⟨vField,eField⟩ : V ⋊[rho] E)).right})
    (Dstar Sstar Qdual Qstar : Type) [Group Dstar] [Group Sstar] [Group Qdual] [Group Qstar]
    (qdual : E6O8DualNormalizerR44.normalPair rho (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) jN.range →* Qdual)
    (hqdual : qdual.ker = regularLevi.comap
      (E6O8DualNormalizerR44.normalPair rho (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) jN.range).subtype)
    (iDual : Dstar →* Sstar) (Lstar : Subgroup Dstar) (sDual : Sstar)
    (qstar : Dstar →* Qstar) (hqstar : qstar.ker = Lstar)
    (dual : Qdual →* Qstar) (hdualFaithful : Function.Injective dual)
    (hdualCentral : (Subgroup.centralizer ({sDual} : Set Sstar)).comap iDual ≤ Lstar)
    (hdualTransport : ∀ n : E6O8DualNormalizerR44.normalPair rho (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))) jN.range, ∃ d : Dstar,
      dual (qdual n) = qstar d ∧ ∃ l : Lstar,
        iDual d * sDual * (iDual d)⁻¹ = iDual l.val * sDual * (iDual l.val)⁻¹)
    (hlowerProper : ((jN.range ⊓ regularLevi).map SemidirectProduct.inl) < (RegularSemilinearExtensionR8.special jN rho).range)
    (hcentralizerPair : Subgroup.centralizer
      ((RegularSemilinearExtensionR8.special jN rho).range : Set (V ⋊[rho] E)) ≤ (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))))

variable
  (Lregular : Grp (Over (Spec (CommRingCat.of k))))
  (iRegularLevi : Lregular ⟶ Greg)
  (hregularOriginal : ∀ n : GroupSchemeFixedPointActionR8.fixedPoints k F,
    regularPoints (jN n) = GroupSchemeNormTransportR12.pointMap k ireg n.val)
  (hRegularLeviImage : ∀ v, v ∈ regularLevi ↔ ∃ x : base k ⟶ Lregular.X,
    regularPoints v = GroupSchemeNormTransportR12.pointMap k iRegularLevi x)
  (hChosenIntersection : ∀ n : base k ⟶ G.X,
    (∃ x : base k ⟶ Lregular.X,
      GroupSchemeNormTransportR12.pointMap k ireg n = GroupSchemeNormTransportR12.pointMap k iRegularLevi x) ↔
    ∃ x : base k ⟶ (Dlevi.group xlevi).X, n = GroupSchemeNormTransportR12.pointMap k (Dlevi.inclusion xlevi) x)
  (Rsource : (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen → cyclotomicClosure) →ₗ[cyclotomicClosure]
    (GroupSchemeFixedPointActionR8.fixedPoints k F → cyclotomicClosure))

local notation "eChosen" => E6O7OriginalLowerCoordinatesR45.lowerEquiv
  k (Dlevi.inclusion xlevi) ireg iRegularLevi FLchosen F hFLchosen jN regularPoints hregularOriginal
  regularLevi hRegularLeviImage hChosenIntersection rho P
  (fun l hl => hregularP ⟨l, hl, rfl⟩) qdual hqdual iDual Lstar sDual qstar hqstar
  dual hdualFaithful hdualCentral hdualTransport cN bN hjN hcN hbN chi0
local notation "Ractual" => E6O7OriginalOperatorCoordinatesR45.originalOperator
  k (Dlevi.inclusion xlevi) ireg iRegularLevi FLchosen F hFLchosen jN regularPoints hregularOriginal
  regularLevi hRegularLeviImage hChosenIntersection rho P
  (fun l hl => hregularP ⟨l, hl, rfl⟩) qdual hqdual iDual Lstar sDual qstar hqstar
  dual hdualFaithful hdualCentral hdualTransport cN bN hjN hcN hbN chi0 Rsource
local notation "seriesActual" => { beta | VirtualFiberProduct.pullbackIrr eChosen beta ∈ sourceSeries }

local notation "finiteChosen" =>
  Finite.of_injective (FiniteModelFixedInclusionR12.fixedMap k (Dlevi.inclusion xlevi) FLchosen F hFLchosen)
    (FiniteModelFixedInclusionR12.fixedMap_injective k (Dlevi.inclusion xlevi) FLchosen F hFLchosen)
include hqOriginal hprojectionKernel hinnerOriginal hgraphLang hregularCorrection
  hpositiveField hpositiveGraph hchosen hpositiveLevi hgraphLevi hchosenDominant hchosenReduced
  hseriesCovariance hseriesRational hdualConjugated hsourceParameter hdualGraphG hdualGraphS
  hdualField hdualGraph
include hker hsurj hc0 hfaith hscalarKernel hinner hgraph hgraphPoints heta
  hfactor himage hlowerProper hcentralizerPair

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
      theta ∈ (seriesSource (gParameter * sParameter * gParameter⁻¹)) ∧ ∀ n,
        chi0 n = ((-1 : cyclotomicClosure)^s * Rsource theta.closureValue n : ℂ))
    (hseries : ∀ (b : ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual →
      Irr.domainConjugate (conjugationAction (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) b) theta ∈ seriesActual)
    (hCovariance : ∀ (b : ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual → ∀ n : (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0),
      Ractual (Irr.domainConjugate (conjugationAction (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))) b) theta).closureValue n =
        Ractual theta.closureValue (conjugationAction (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) b.val n))
    (hGalois : ∀ (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : (E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)),
        Ractual (fun m => tau (theta.closureValue m)) n = tau (Ractual theta.closureValue n))
    (D : CompactSupportEquivariantContextR9.Input k ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0) × ((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0))))
    (hBDR : ∀ (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual →
      FiniteBimoduleContractionR8.contract
        (originalNormalTrace (p := p) (C := C) (ell := ell)
          («k» := k)           («F» := F)           («rho» := rho)           («jN» := jN)
          («cN» := cN)           («bN» := bN)           («hjN» := hjN)           («hcN» := hcN)
          («hbN» := hbN)           («chi0» := chi0)           («I» := I)           («positive» := positive)
          («Dlevi» := Dlevi)           («xlevi» := xlevi)           («hLeviImages» := hLeviImages)           («Greg» := Greg)
          («ireg» := ireg)           («regularPoints» := regularPoints)           («FLchosen» := FLchosen)           («hFLchosen» := hFLchosen)
          («hIF» := hIF)           («hpositiveF» := hpositiveF)           («hregularFixedPoint» := hregularFixedPoint)           («hpositiveFixedPoint» := hpositiveFixedPoint)
          («seriesSource» := seriesSource)           («gParameter» := gParameter)           («sParameter» := sParameter)           («Gamma» := Gamma)
          («i» := i)           («graph» := graph)           («hcompat» := hcompat)           («L» := L)
          («hgraphP» := hgraphP)           («hinnerP» := hinnerP)           («leviRadical» := leviRadical)           («graphRadical» := graphRadical)
          («hLevi» := hLevi)           («hGraph» := hGraph)           («a» := a)           («r» := r)
          («horder» := horder)           («hgen» := hgen)           («phi» := phi)           («y» := y)
          («hcoord» := hcoord)           («F0» := F0)           («Freg» := Freg)           («hinner» := hinner)
          («hFreg» := hFreg)           («hregularPoint» := hregularPoint)           («hGraphComm» := hGraphComm)           («hroot» := hroot)
          («j» := j)           («hi» := hi)           («hft» := hft)           («hqc» := hqc)
          («haff» := haff)           («hred» := hred)           («hQuotient» := hQuotient)           («hOrbit» := hOrbit)
          («Q» := Q)           («T» := T)           («step» := step)           («hstep» := hstep)
          («hImage» := hImage)           («eta» := eta)           («hF» := hF)           («heta» := heta)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * FiniteBimoduleContractionR8.contract
          (eulerTrace C D.source ell D.sourceAction) (theta : _ → ℂ) n)
    (hDL : ∀ (theta : Irr (((E6O8OriginalFullActorR44.normal jN cN rho bN hjN hcN hbN chi0)).subgroupOf ((pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))).subgroupOf (E6O8OriginalFullActorR44.actor jN cN rho bN hjN hcN hbN chi0)))), theta ∈ seriesActual →
      FiniteBimoduleContractionR8.contract
        (eulerTrace C D.target ell D.targetAction) (theta : _ → ℂ) =
        fun n => (Ractual theta.closureValue n : ℂ))
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G),
    ∃ theta : Irr (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen),
      theta ∈ (seriesSource (gParameter * sParameter * gParameter⁻¹)) ∧
      (∀ n, chi0 n = ((-1 : cyclotomicClosure)^s * Rsource theta.closureValue n : ℂ)) ∧
      ∃ Q : CyclotomicMatchedPairRealization (GroupSchemeFixedPointActionR8.fixedPoints k F)
        chi0.realization (SelectorStabilizerGeometryR2.automorphisms chi0),
        Q.pair.alpha.field = theta.field := by
  letI : Finite (GroupSchemeFixedPointActionR8.fixedPoints k FLchosen) := finiteChosen
  intro hSignedSource hseries hCovariance hGalois D hBDR hDL hBrauer
  obtain ⟨hfieldWord, hgraphWord⟩ :=
    E6O7PositiveParameterPairR46.original_parameter_pair_words
      k G Greg rho I positive Dlevi xlevi hLeviImages ireg regularPoints projection
      qOriginal hqOriginal hprojectionKernel hinnerOriginal phiPositive gammaPositive
      weylPoint langPoint hgraphLang vField hregularCorrection eField eGraph
      hpositiveField hpositiveGraph iBefore psiChosen gammaChosen hchosen
      hpositiveLevi hgraphLevi hchosenDominant hchosenReduced F FLchosen hFLchosen
      hIF hpositiveF jN cN bN hjN hcN hbN hregularFixedPoint hpositiveFixedPoint
      FD seriesSource dualAction hseriesCovariance hseriesRational
      sourceField dualField dualGraph gParameter sParameter hdualConjugated
      hsourceParameter hdualGraphG hdualGraphS hdualField hdualGraph
  exact E6O8ChosenOperatorConclusionR46.exists_original_realization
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
    («P» := (pairStabilizer xlevi (E6O7OriginalLowerActionR45.lowerAction
  k G Dlevi xlevi (representative k G rho I positive) hLeviImages F FLchosen hFLchosen
  (representative_commutes k G rho I positive F hIF hpositiveF)
  (action jN cN rho bN hjN hcN hbN)
  (original_upper_point k G rho I positive F jN cN bN hjN hcN hbN
    hregularFixedPoint hpositiveFixedPoint)) (seriesSource (gParameter * sParameter * gParameter⁻¹))))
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
    («gammaWord» := ((SemidirectProduct.inr eGraph : V ⋊[rho] E))) («fieldWord» := ((⟨vField,eField⟩ : V ⋊[rho] E)))
    (hgammaWord := hgraphWord) (hfieldWord := hfieldWord) (himage := himage)
    (qdual := qdual) (hqdual := hqdual) (iDual := iDual) (Lstar := Lstar) (sDual := sDual)
    (qstar := qstar) (hqstar := hqstar) (dual := dual)
    (hdualFaithful := hdualFaithful) (hdualCentral := hdualCentral)
    (hdualTransport := hdualTransport) (hlowerProper := hlowerProper)
    (hcentralizerPair := hcentralizerPair)
    (s := s)
    (d := d)
    (hSignedSource := hSignedSource)
    (hseries := hseries)
    (hCovariance := hCovariance)
    (hGalois := hGalois)
    (D := D)
    (hBDR := hBDR)
    (hDL := hDL)
    (hBrauer := hBrauer)
    (Lchosen := Dlevi.group xlevi) (Lregular := Lregular)
    (iChosen := Dlevi.inclusion xlevi) (iRegularLevi := iRegularLevi)
    (FLchosen := FLchosen) (hFLchosen := hFLchosen)
    (hregularOriginal := hregularOriginal) (hRegularLeviImage := hRegularLeviImage)
    (hChosenIntersection := hChosenIntersection) (Rsource := Rsource)
    («sourceSeries» := (seriesSource (gParameter * sParameter * gParameter⁻¹)))

end Feit.E6O8PositivePairConclusionR46
