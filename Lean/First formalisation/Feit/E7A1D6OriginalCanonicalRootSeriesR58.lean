import Feit.E7A1D6OriginalDictionarySeriesR58

/-! Derive the three redundant original root-coordinate premises locally.
The SAME theta/alpha6/alpha7 coordinates give nonzero quotient vectors; the
completed original kernel theorem then proves that these roots lie outside J.
The literal four-root J is nonempty. One completed dictionary caller returns
the SAME prescribed chi0 and full actor. All actual root/coroot/base/norm,
s-evaluation, normalizer/rank-one4.23, Hecke/splitting, cover and source117
interpretation remains explicit. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators
namespace Feit.E7A1D6OriginalCanonicalRootSeriesR58
section Caller
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)
open E7A1D6PrincipalFixedUpperR54 (complexLine)
open E7OddConnectedInvolutionSeriesR39
open E7OrderSixLattice E7A1D6OriginalRelativeQuotientR58
  E7A1D6OriginalPositiveFamilyR58 E7A1D6OriginalNormalizerBlockR58
  E7A1D6OriginalRelativeSixPointR58 CarterRelativeActionR14

private theorem theta_coordinate :
    coordinateMap (integralEmbedding (-affineRoot)) = canonicalVector 0 := by
  change ((2 : ℚ) / 2, ((1 : ℚ) - 2 / 2, (2 : ℚ) - 1 - 2 / 2)) = (1, (0, 0))
  norm_num

private theorem simple_five_coordinate :
    coordinateMap (coordinateVector 5) = canonicalVector 1 := by
  norm_num [coordinateMap, coordinateVector, Pi.single_apply, canonicalVector,
    Fin.ofNat, Fin.ext_iff]

private theorem simple_six_coordinate :
    coordinateMap (coordinateVector 6) = canonicalVector 2 := by
  change ((0 : ℚ) / 2, ((1 : ℚ) - 0 / 2, (0 : ℚ) - 1 - 0 / 2)) = (0, (1, -1))
  norm_num

private theorem canonical_nonzero (i : Fin 3) : canonicalVector i ≠ 0 := by
  fin_cases i <;> norm_num [canonicalVector]

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (S : Subgroup G)

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C

open CentralQuotientFixedObstruction
open E7A1D6RawBranchesFullCoverR55 (NonlinearData)

variable (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  [S.Normal] [hLowerNormal : (lower F.phi S).Normal]
  (hcentral : Subgroup.centralizer (lower F.phi S : Set (Ambient F.phi)) = ⊥)
  (phi delta : MulAut S)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
  (fieldLift diagonalLift : Ambient F.phi)
  (hfield : ∀ s : S, SemidirectProduct.inl (phi s : G) =
    fieldLift * SemidirectProduct.inl (s : G) * fieldLift⁻¹)
  (hdiagonal : ∀ s : S, SemidirectProduct.inl (delta s : G) =
    diagonalLift * SemidirectProduct.inl (s : G) * diagonalLift⁻¹)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hAA : BrauerRealisationInput (⊤ : Subgroup (MulAut S)))
  (hSub : ∀ H : Subgroup (Ambient F.phi), BrauerRealisationInput H)
  (hASub : ∀ H : Subgroup (⊤ : Subgroup (MulAut S)), BrauerRealisationInput H)
  {U : Type} [Group U] [Finite U]
  (C0 : UniversalPerfectCentralCover U S) (hScenter : Subgroup.center S = ⊥)

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcentral hLowerNormal
  hform hfield hdiagonal hAmbient hAA hSub hASub hScenter in
/- Construct the SAME nonlinear representation and its raw data internally;
all remaining original root/HC/label applicability data stay explicit. -/
theorem original_series_from_original_canonical_roots
    (hp2 : p.Coprime 2)
    {Gbar L : Type*} [Group Gbar] [CommGroup L]
    (Cbar : Subgroup Gbar) [Cbar.Normal] (Fbar : Gbar →* Gbar)
    (hfix : ∀ c ∈ Cbar, Fbar c = c) (hcentralBar : Cbar ≤ Subgroup.center Gbar)
    (f : L →* L) (mu : L →* Gbar) (hmu : Function.Injective mu)
    (hF : ∀ c, Fbar (mu c) = mu (f c))
    (eta : sourceFixed f →* targetFixed Cbar Fbar hfix)
    (hproject : ∀ a : sourceFixed f, ∀ c : L, c * c = (a : L) →
      QuotientGroup.mk' Cbar (mu c) = (eta a).val)
    (hroots : ∀ a : sourceFixed f, ∃ c : L, c * c = (a : L))
    (e : targetFixed Cbar Fbar hfix ≃* G)
    (hS : (fixedProjection Cbar Fbar hfix).range.map e.toMonoidHom = S)
    (sigma : MulAut (sourceFixed f))
    (hcov : ∀ a, F.phi (e (eta a)) = e (eta (sigma a)))
    (a0 : sourceFixed f) (ha0 : ¬IsSquare a0)
    (hpoint : e (eta a0) ∈ D.T)
    (x0 y0 : G) (hx0 : x0 ∈ S) (hy0 : y0 ∈ S) (hxy0 : x0 * y0 ≠ y0 * x0)
    {Td DualFinite DualGeom DualAdjoint : Type*}
    [Group Td] [Group DualFinite] [Group DualGeom] [Group DualAdjoint]
    (dualS : Td) (dualLeviMap : Td →* DualFinite)
    (dualPoint : DualFinite →* DualGeom) (dualProjection : DualGeom →* DualAdjoint)
    (dualCenter : Subgroup DualFinite) (dualZ : dualCenter)
    (dualKernel : ∀ x, dualProjection x = 1 → x ∈ Subgroup.center DualGeom)
    (dualCentralizerLift : ∀ y,
      Commute y (dualProjection (dualPoint (dualLeviMap dualS))) →
        ∃ m, Commute m (dualPoint (dualLeviMap dualS)) ∧ dualProjection m = y)
    (dualZKernel : dualProjection (dualPoint dualZ.val) = 1)
    (dualZNontrivial : dualPoint dualZ.val ≠ 1)
    (semisimple : DualFinite → Prop) (ambientSeries : DualFinite → Set (Irr G))
    (ambientPartition : E7A1D6OriginalPairedSeriesR57.RationalPartitionInput
      semisimple ambientSeries)
    (ambientDuality : dualCenter →* (G →* ℂˣ))
    (ambientDualityInjective : Function.Injective ambientDuality)
    (ambientTwist : E7A1D6OriginalPairedSeriesR57.CentralActionInput
      semisimple ambientSeries dualCenter ambientDuality)
    (dualSemisimple : semisimple (dualLeviMap dualS))
    (dualZSemisimple : semisimple (dualZ.val * dualLeviMap dualS))
    (hindex : Nat.card (G ⧸ S) = 2)
    (EN : Set (Irr U))
    {A1G D6G CentralD CentralN : Type*}
    [Group A1G] [Group D6G] [Group CentralD] [Group CentralN]
    [Finite A1G] [Finite D6G] [Finite CentralD] [Finite CentralN]
    (UA : Set (Irr A1G)) (UB : Set (Irr D6G))
    (UD : Set (Irr CentralD)) (UN : Set (Irr CentralN))
    (a1 : Fin 2 ≃ UA) (d6 : (D6PrincipalLabels ⊕ B2Labels) ≃ UB)
    (isogenyD : (UA × UB) ≃ UD) (isogenyN : (UA × UB) ≃ UN)
    (jordanD : (ambientSeries (dualLeviMap dualS)) ≃ UD) (jordanN : EN ≃ UN)
    (hSFTV : ∀ chi ∈ (ambientSeries (dualLeviMap dualS)), ∀ theta : Irr U,
      Irr.LiesAbove (S.subtype.comp C0.projection) theta chi → theta ∈ EN)
    (nonlinearJ : Finset I)
    (nonlinearSupport : nonlinearJ ⊆ b.support)
    (hcSupport : CarterHCSourceUniquenessInputR57.SupportUniquenessInput C geo)
    (sourceSeries : ∀ J : Finset I, Td → Set (C.levi J → ℂ))
    (seriesInduction : CarterRationalSeriesInductionR57.SupportedInductionInput
      C geo (fun J => sourceSeries J dualS) (ambientSeries (dualLeviMap dualS)))
    (duality : Td →* (C.levi nonlinearJ →* ℂˣ))
    (dualityInjective : Function.Injective duality)
    (dualSNontrivial : dualS ≠ 1) (dualSSquare : dualS ^ 2 = 1)
    (dualityField : ∀ z, duality dualS (lowerAction F.phi (C.levi nonlinearJ) 1
      (F.levi_map nonlinearJ) (Subgroup.one_mem _) z) = duality (dualS ^ p) z)
    (nonlinearCentralTwist : E7A1D6OriginalCentralSeriesR57.CentralTwistInput
      duality (sourceSeries nonlinearJ))
    (principalDictionary : ∀ z, sourceSeries ∅ z =
      {fun t => (duality z (E7A1D6OriginalSameLineR56.torusInclusion C nonlinearJ t) : ℂ)})
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (principalHecke : E7A1D6PrincipalSelectedSeriesR55.SelectedData
      C hstruct hroot hlevi (k := k) ∅ (Finset.empty_subset _) (E7A1D6OriginalSameLineR56.principalSource C nonlinearJ (E7A1D6OriginalDualLineR57.rationalSource (duality dualS)
      (TrialityIsolatedDualInvolutionR55.original_quadratic duality dualS dualSSquare))))
    (principalHC : (Fin 2 × D6PrincipalLabels) ≃
      {chi : Irr G | Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b ∅))
        (standardInflated C (geo) ∅ (Finset.empty_subset _)
          (linearCharacterRepresentation (complexLine (E7A1D6OriginalSameLineR56.principalSource C nonlinearJ (E7A1D6OriginalDualLineR57.rationalSource (duality dualS)
      (TrialityIsolatedDualInvolutionR55.original_quadratic duality dualS dualSSquare))))))).character (chi : G → ℂ) ≠ 0})
    (nonlinearModel : Type)
    [Group nonlinearModel]
    {rationalSpace : Type*} [AddCommGroup rationalSpace] [Module ℚ rationalSpace]
    [FiniteDimensional ℚ rationalSpace]
    (rationalModel : Representation ℚ nonlinearModel rationalSpace)
    (nonlinearPi : C.levi (nonlinearJ) →* nonlinearModel)
    {LeviGeom AdjointGeom : Type} [Group LeviGeom] [Group AdjointGeom]
    (adjointQ : LeviGeom →* AdjointGeom)
    (leviF : LeviGeom →* LeviGeom) (adjointF : AdjointGeom →* AdjointGeom)
    (adjointFcov : ∀ x, adjointQ (leviF x) = adjointF (adjointQ x))
    (adjointQsurjective : Function.Surjective adjointQ)
    (Fbase K : Type) [Field Fbase] [Fintype Fbase] [Field K] [Algebra Fbase K]
    [IsAlgClosed K]
    (centerModel : Grp (Over (Spec (CommRingCat.of K)))) (centerF : End centerModel)
    (eCenter : (AlgebraicSchemeActionR8.base K ⟶ centerModel.X) ≃* adjointQ.ker)
    (centerForward : ∀ z,
      (eCenter (GroupSchemeFixedPointActionR8.pointEnd K centerF z) : LeviGeom) =
        leviF (eCenter z))
    (langInput : FiniteModelSteinbergGeneralR11.LangStatement)
    (centerDomain : FiniteModelSteinbergR11.Domain Fbase K centerModel centerF)
    (eLevi : C.levi nonlinearJ ≃* E8RealOddOriginalFixedQuotientR50.fixed leviF)
    (eAdjoint : E8RealOddOriginalFixedQuotientR50.fixed adjointF ≃* nonlinearModel)
    (nonlinearPi_eq : nonlinearPi = E7A1D6OriginalAdjointProjectionR56.originalProjection
      adjointQ leviF adjointF adjointFcov eLevi eAdjoint)
    (nonlinearRadicals : Finset I → Subgroup (nonlinearModel))
    (nonlinearRadicalMap : ∀ K, K ⊂ nonlinearJ →
      ((C.radical b K).subgroupOf (C.levi (nonlinearJ))).map
        (nonlinearPi) = nonlinearRadicals K)
    (nonlinearField : MulAut (nonlinearModel))
    (positiveLevi : LeviGeom →* LeviGeom)
    (positiveAdjoint : AdjointGeom →* AdjointGeom)
    (positiveQuotient : ∀ x, adjointQ (positiveLevi x) = positiveAdjoint (adjointQ x))
    (positiveLeviModel : ∀ z,
      (eLevi (lowerAction F.phi (C.levi nonlinearJ) 1
        (F.levi_map nonlinearJ) (Subgroup.one_mem _) z)).val =
        positiveLevi (eLevi z).val)
    (positiveAdjointModel : ∀ z,
      (eAdjoint.symm (nonlinearField z)).val = positiveAdjoint (eAdjoint.symm z).val)
    (adjointUnipotent : Set (nonlinearModel → ℂ))
    (adjointUnipotentPullback : ∀ u ∈ adjointUnipotent,
      (fun l => u (nonlinearPi l)) ∈ sourceSeries nonlinearJ 1)
    (adjointPsi : Irr nonlinearModel)
    (adjointUnipotentCuspidal : Irr nonlinearModel → Prop)
    (adjointCuspidalUnipotent : ∀ tau, adjointUnipotentCuspidal tau →
      (tau : nonlinearModel → ℂ) ∈ adjointUnipotent)
    (adjointPsiMember : adjointUnipotentCuspidal adjointPsi)
    (adjointPsiUnique : ∀ tau, adjointUnipotentCuspidal tau → tau = adjointPsi)
    (adjointPsiFieldStable : ∀ tau, adjointUnipotentCuspidal tau →
      adjointUnipotentCuspidal (Irr.domainConjugate nonlinearField tau))
    (adjointPsiTrace : (fun g => algebraMap ℚ ℂ (rationalModel.character g)) =
      (adjointPsi : nonlinearModel → ℂ))
    (adjointCharacterCuspidal : ∀ K, K ⊂ nonlinearJ →
      (∑ᶠ u : nonlinearRadicals K, adjointPsi u.val) = 0)
    (SC : Type) [Group SC] (scProjection : SC →* G)
    (coverEquiv : U ≃* SC)
    (coverSquare : ∀ u, scProjection (coverEquiv u) = (C0.projection u : G))
    (scUnipotent : E7A1D6OriginalCoverUnipotentR57.UnipotentPullbackInput
      (nonlinearPi.comp (scProjection.subgroupComap (C.levi nonlinearJ)))
      adjointUnipotent)
    (nonlinearHC : (Fin 2 × B2Labels) ≃
      {chi : Irr G | Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b (nonlinearJ)))
        (standardInflated C (geo) (nonlinearJ) (nonlinearSupport)
          (E7A1D6ConstructedNonlinearSourceR55.original_representation
        (E7A1D6OriginalRationalModelR57.coordinates rationalModel) (nonlinearPi) ((duality dualS))))).character (chi : G → ℂ) ≠ 0})
    (nonlinearA : (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).T → IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C (geo) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))) (CarterOriginalCommutantInterfaceR25.action C (geo) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))))
    (nonlinearParam : (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).T → ℚ)
    (nonlinearNormalized : CarterOriginalNormalizedHeckeInputR28.NormalizedSupportedFamily
      C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))
      (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).T (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).hT (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).hlin nonlinearA nonlinearParam)
    (relativeCoordinates : X ≃ₗ[ℚ] RationalSpace) (relativeSimple : Fin 7 → I)
    (relativeSimpleCoordinates : ∀ i, relativeCoordinates (P.root (relativeSimple i)) = coordinateVector i)
    (hOriginalBase : b.support = Finset.univ.image relativeSimple)
    (hOriginalRootNorm : ∀ a, E7A1D6OriginalPositiveBoundR58.cartanNorm
      (relativeCoordinates (P.root a)) = 2)
    (relativeSimplePairing : ∀ i x, P.coroot' (relativeSimple i) x =
      cartanPairing (relativeCoordinates x) i)
    (relativeJ : nonlinearJ = d4Indices.image relativeSimple)
    (relativeLattice : I → Lattice) (relativeLatticeCoordinates : ∀ a, relativeCoordinates (P.root a) = integralEmbedding (relativeLattice a))
    (relativeNormalizer : NormalizerRootSquare C nonlinearJ relativeCoordinates (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS)))
    {RelativeValueField : Type*} [Field RelativeValueField] (relativeEvaluation : I → RelativeValueFieldˣ)
    (relativeEvaluationParity : ∀ a, relativeEvaluation a = (-1 : RelativeValueFieldˣ) ^ (relativeLattice a 0))
    (hOriginalOdd : (-1 : RelativeValueFieldˣ) ≠ 1)
    (relativeTheta : I)
    (relativeThetaCoordinates : relativeCoordinates (P.root relativeTheta) =
      integralEmbedding (-affineRoot))
    (relativeThetaCoroot : P.coroot relativeTheta =
      ∑ i, integralEmbedding (-affineRoot) i • P.coroot (relativeSimple i))
    (relativeRoots : Fin 3 → I)
    (relativeRootsIdentity : relativeRoots = ![relativeTheta, relativeSimple 5, relativeSimple 6])
    (relativeRootPositive : ∀ i, b.IsPos (relativeRoots i))
    (relativeBases : Fin 3 → P.Base) (relativeBaseSupport : ∀ i, insert (relativeRoots i) nonlinearJ ⊆ (relativeBases i).support)
    (relativeWallSquare : ∀ i, (wall C (longest) (relativeBases i) nonlinearJ (relativeRoots i)) ^ 2 = 1)
    (relativeWallPair : ∀ i, pairStabilizes C nonlinearJ (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS)) (wall C (longest) (relativeBases i) nonlinearJ (relativeRoots i)))
    (relativeDegrees : ∀ i, unequalRankOneDegrees C (hg) (relativeBases i) nonlinearJ (relativeRoots i) (relativeBaseSupport i) (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS)))
    (nonlinearPowers : CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers
      (Fintype.card k) nonlinearParam)
    (nonlinearSplitting : ∀ a : (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).T → ℕ,
      HeckePrescribedSplittingInputR28.PrescribedSplittingInput
        (CarterGammaCoxeterSystemR18.system C (hBN) (root) (hg) (longest)
          nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS)) (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).T (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).hT
          (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).hlin (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).hextreme (CarterOriginalSimpleFamilyR55.original_simple_family C (hBN) (root) (hg) (longest) nonlinearJ nonlinearSupport (E7A1D6ConstructedNonlinearSourceR55.original_representation (E7A1D6OriginalRationalModelR57.coordinates rationalModel) nonlinearPi (duality dualS))).hgenerate)
        (Fintype.card k) a nonlinearParam)
    (chi0 : OrdinaryIrreducibleCharacter U) (hmember : Irr.ofOrdinary chi0 ∈ EN) :
    Nonempty (CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer) := by
  have nonlinearNonempty : nonlinearJ.Nonempty := by
    refine ⟨relativeSimple 1, ?_⟩
    rw [relativeJ]
    exact Finset.mem_image.mpr ⟨1, by norm_num [d4Indices], rfl⟩
  have relativeRootCoordinates : ∀ i,
      coordinateMap (relativeCoordinates (P.root (relativeRoots i))) = canonicalVector i := by
    intro i
    rw [relativeRootsIdentity]
    fin_cases i
    · change coordinateMap (relativeCoordinates (P.root relativeTheta)) = canonicalVector 0
      rw [relativeThetaCoordinates]
      exact theta_coordinate
    · change coordinateMap (relativeCoordinates (P.root (relativeSimple 5))) = canonicalVector 1
      rw [relativeSimpleCoordinates]
      exact simple_five_coordinate
    · change coordinateMap (relativeCoordinates (P.root (relativeSimple 6))) = canonicalVector 2
      rw [relativeSimpleCoordinates]
      exact simple_six_coordinate
  have relativeRootOutside : ∀ i, relativeRoots i ∉ nonlinearJ := by
    intro i hi
    have hspan : P.root (relativeRoots i) ∈ C.rootSpan nonlinearJ :=
      Submodule.subset_span ⟨relativeRoots i, hi, rfl⟩
    have hz : coordinateMap (relativeCoordinates (P.root (relativeRoots i))) = 0 := by
      change P.root (relativeRoots i) ∈
        LinearMap.ker (coordinateMap.comp relativeCoordinates.toLinearMap)
      rw [originalMap_kernel C nonlinearJ relativeCoordinates relativeSimple
        relativeSimpleCoordinates relativeJ]
      exact hspan
    exact canonical_nonzero i ((relativeRootCoordinates i).symm.trans hz)
  exact E7A1D6OriginalDictionarySeriesR58.original_series_from_original_dictionary
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (S := S) (hconnected := hconnected) (hproduct := hproduct)
    (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
    (hG1 := hG1) (hG2 := hG2) (hcentral := hcentral)
    (phi := phi) (delta := delta) (hform := hform)
    (fieldLift := fieldLift) (diagonalLift := diagonalLift)
    (hfield := hfield) (hdiagonal := hdiagonal)
    (hAmbient := hAmbient) (hAA := hAA) (hSub := hSub) (hASub := hASub)
    (C0 := C0) (hScenter := hScenter)
    (hp2 := hp2) (hpoint := hpoint)
    (Cbar := Cbar) (Fbar := Fbar) (hfix := hfix) (hcentralBar := hcentralBar)
    (f := f) (mu := mu) (hmu := hmu) (hF := hF) (eta := eta)
    (hproject := hproject) (hroots := hroots) (e := e) (hS := hS)
    (sigma := sigma) (hcov := hcov) (a0 := a0) (ha0 := ha0)
    (x0 := x0) (y0 := y0) (hx0 := hx0) (hy0 := hy0) (hxy0 := hxy0)
    (dualLeviMap := dualLeviMap) (dualPoint := dualPoint)
    (dualProjection := dualProjection) (dualCenter := dualCenter) (dualZ := dualZ)
    (dualKernel := dualKernel) (dualCentralizerLift := dualCentralizerLift)
    (dualZKernel := dualZKernel) (dualZNontrivial := dualZNontrivial)
    (semisimple := semisimple) (ambientSeries := ambientSeries)
    (ambientPartition := ambientPartition) (ambientDuality := ambientDuality)
    (ambientTwist := ambientTwist) (dualSemisimple := dualSemisimple)
    (dualZSemisimple := dualZSemisimple)
    (ambientDualityInjective := ambientDualityInjective)
    (hindex := hindex) (EN := EN)
    (UA := UA) (UB := UB) (UD := UD) (UN := UN) (a1 := a1) (d6 := d6)
    (isogenyD := isogenyD) (isogenyN := isogenyN) (jordanD := jordanD) (jordanN := jordanN)
    (hSFTV := hSFTV)
    (duality := duality) (dualityInjective := dualityInjective)
    (dualS := dualS) (dualSNontrivial := dualSNontrivial)
    (dualSSquare := dualSSquare) (dualityField := dualityField)
    (nonlinearCentralTwist := nonlinearCentralTwist) (principalDictionary := principalDictionary)
    (fieldInput := fieldInput) (principalHecke := principalHecke)
    (principalHC := principalHC)
    (nonlinearModel := nonlinearModel)
    (nonlinearJ := nonlinearJ)
    (nonlinearSupport := nonlinearSupport)
    (nonlinearNonempty := nonlinearNonempty) (hcSupport := hcSupport)
    (sourceSeries := sourceSeries) (seriesInduction := seriesInduction)
    (rationalModel := rationalModel)
    (nonlinearPi := nonlinearPi)
    (adjointQ := adjointQ) (leviF := leviF) (adjointF := adjointF)
    (adjointFcov := adjointFcov) (adjointQsurjective := adjointQsurjective)
    (Fbase := Fbase) (K := K) (centerModel := centerModel) (centerF := centerF)
    (eCenter := eCenter) (centerForward := centerForward)
    (langInput := langInput) (centerDomain := centerDomain)
    (eLevi := eLevi) (eAdjoint := eAdjoint) (nonlinearPi_eq := nonlinearPi_eq)
    (nonlinearRadicals := nonlinearRadicals)
    (nonlinearRadicalMap := nonlinearRadicalMap)
    (adjointCharacterCuspidal := adjointCharacterCuspidal)
    (nonlinearField := nonlinearField)
    (positiveLevi := positiveLevi) (positiveAdjoint := positiveAdjoint)
    (positiveQuotient := positiveQuotient) (positiveLeviModel := positiveLeviModel)
    (positiveAdjointModel := positiveAdjointModel)
    (adjointUnipotent := adjointUnipotent) (adjointUnipotentPullback := adjointUnipotentPullback)
    (adjointCuspidalUnipotent := adjointCuspidalUnipotent)
    (adjointPsi := adjointPsi) (adjointUnipotentCuspidal := adjointUnipotentCuspidal)
    (adjointPsiMember := adjointPsiMember) (adjointPsiUnique := adjointPsiUnique)
    (adjointPsiFieldStable := adjointPsiFieldStable)
    (adjointPsiTrace := adjointPsiTrace)
    (SC := SC) (scProjection := scProjection) (coverEquiv := coverEquiv)
    (coverSquare := coverSquare) (scUnipotent := scUnipotent)
    (nonlinearA := nonlinearA) (nonlinearParam := nonlinearParam)
    (nonlinearNormalized := nonlinearNormalized)
    (relativeCoordinates := relativeCoordinates)
    (relativeSimple := relativeSimple)
    (relativeSimpleCoordinates := relativeSimpleCoordinates)
    (hOriginalBase := hOriginalBase)
    (hOriginalRootNorm := hOriginalRootNorm)
    (relativeSimplePairing := relativeSimplePairing)
    (relativeJ := relativeJ)
    (relativeLattice := relativeLattice)
    (relativeLatticeCoordinates := relativeLatticeCoordinates)
    (relativeNormalizer := relativeNormalizer)
    (relativeEvaluation := relativeEvaluation)
    (relativeEvaluationParity := relativeEvaluationParity)
    (hOriginalOdd := hOriginalOdd)
    (relativeTheta := relativeTheta)
    (relativeThetaCoordinates := relativeThetaCoordinates)
    (relativeThetaCoroot := relativeThetaCoroot)
    (relativeRoots := relativeRoots)
    (relativeRootsIdentity := relativeRootsIdentity)
    (relativeRootCoordinates := relativeRootCoordinates)
    (relativeRootPositive := relativeRootPositive)
    (relativeRootOutside := relativeRootOutside)
    (relativeBases := relativeBases)
    (relativeBaseSupport := relativeBaseSupport)
    (relativeWallSquare := relativeWallSquare)
    (relativeWallPair := relativeWallPair)
    (relativeDegrees := relativeDegrees)
    (nonlinearPowers := nonlinearPowers) (nonlinearSplitting := nonlinearSplitting)
    (nonlinearHC := nonlinearHC)
    (chi0 := chi0) (hmember := hmember)

end Caller
end Feit.E7A1D6OriginalCanonicalRootSeriesR58
