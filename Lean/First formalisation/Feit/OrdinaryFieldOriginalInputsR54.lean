import Feit.OrdinaryFieldOriginalRealizationR43

/-!
Raw source packages for the two retained ordinary-field unipotent constructions.
All geometry, Harish--Chandra occurrence, field and cohomology premises are
retained literally. Neither a lower extension nor a matched/source conclusion
is an input. This package does not itself assert the family classification.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Representation NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj CategoryTheory.Obj MatrixGroups
namespace Feit.OrdinaryFieldOriginalInputsR54
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 FieldPrimeCyclicTwelveSubsystemR32
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open CarterOriginalBaseFactProposalsR14 CarterConstructedOriginalDataR16
open CarterConstructedLongestFactsR15 CarterOffGammaRawReverseR15
open CarterOriginalCharacterExtensionR25 OrdinaryFieldLocalGlobalUpperR32
open OrdinaryFieldOriginalConclusionR33
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)

variable (F0 L : Type) [Field F0] [Fintype F0] [Field L]
  [Algebra F0 L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) f)]
  (p : ℕ) (chi : Irr (fixed (pointEnd L sigma) f))

local notation "S" => fixed (pointEnd L sigma) f
local notation "phi" => automorphism (pointEnd L sigma) f hf

/-- The common original geometry and actual induced-character occurrence. -/
structure Common where
  lang : FiniteModelSteinbergGeneralR11.LangStatement
  domain : FiniteModelSteinbergR11.Domain F0 L G sigma
  automorphisms : G2OriginalIsolatedOddR29.FieldRecognition phi f
  I : Type
  X : Type
  Y : Type
  [finiteI : Fintype I]
  [addX : AddCommGroup X]
  [moduleX : Module ℚ X]
  [addY : AddCommGroup Y]
  [moduleY : Module ℚ Y]
  pairing : RootPairing I ℚ X Y
  [crystallographic : pairing.IsCrystallographic]
  [reduced : pairing.IsReduced]
  base : pairing.Base
  bn : BNSubgroups S
  coordinates : RootCoordinates pairing base bn
  structural : StructuralDomain coordinates p
  rootTransport : RootTransporterSignature coordinates p
  levi : StandardLeviSignature coordinates p
  connected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    coordinates structural rootTransport levi
  product : ReducedWordProductSignature coordinates p
  two : FixedBaseTwoSignature coordinates p
  unramified : FixedBaseUnramifiedSignature coordinates p
  equalDegree : FixedBaseEqualDegreeSignature coordinates p
  geometry1 : ReducedGeometrySignature coordinates p
  geometry2 : AdditiveGeometrySignature coordinates p
  k : Type
  [fieldk : Field k]
  [finitek : Fintype k]
  pinning : SplitFieldPinning coordinates k
  fieldAction : FieldAction coordinates pinning
  action_eq : fieldAction.phi = phi
  J : Finset I
  support : J ⊆ base.support
  dimension : ℕ
  rho : Representation ℂ (coordinates.levi J) (Fin dimension → ℂ)
  irreducible : IsIrreducible rho
  cuspidal : Cuspidal coordinates J rho
  ambientBrauer : BrauerRealisationInput (Ambient phi)
  parabolicBrauer : BrauerRealisationInput (carrier phi (coordinates.parabolic base J) 1)
  leviBrauer : BrauerRealisationInput (carrier phi (coordinates.levi J) 1)
  occurrence : characterInnerProduct
    (Representation.ind (Subgroup.subtype (coordinates.parabolic base J))
      (standardInflated coordinates
        (standardGeometry coordinates (original_geometry coordinates structural rootTransport levi))
        J support rho)).character (chi : S → ℂ) ≠ 0
  K : IntermediateField ℚ ℂ
  [finiteK : FiniteDimensional ℚ K]
  field_eq : K = cyclotomicField 12
  lambda_field : (sourceCharacter coordinates J rho irreducible).field ≤ K
  chi_field : chi.field ≤ K
  cyclotomic : K ≤ cyclotomicClosure
  contains_i : Complex.I ∈ K
  invariant : ∀ g, chi (phi g) = chi g
  subgroupBrauer : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H
  Fp : Type
  E : Type
  [fieldFp : Field Fp]
  [finiteFp : Finite Fp]
  [fieldE : Field E]
  [algebraE : Algebra Fp E]
  [characteristicE : CharP E p]
  quadratic : Module.finrank Fp E = 2
  prime_card : Nat.card Fp = p
  prime_subsystem : PrimeSubsystemInput (pointEnd L sigma) Fp E p quadratic
  unipotents : Set (Irr S)
  omega : unipotents → ℂ
  completion : ∀ alpha : cyclotomicClosureˣ,
    FinitePlaceGalois.CompletionInput (baseField phi K cyclotomic contains_i alpha)
      (coefficientField phi K cyclotomic contains_i alpha)

attribute [instance] Common.finiteI Common.addX Common.moduleX Common.addY Common.moduleY
  Common.crystallographic Common.reduced Common.fieldk Common.finitek Common.finiteK
  Common.fieldFp Common.finiteFp Common.fieldE Common.algebraE Common.characteristicE

/-- The toral branch supplies only the trivial cuspidal trace and its original
Frobenius-root compatibility, not an upper or lower representation. -/
structure Toral where
  common : Common F0 L G sigma f hf p chi
  trivial : ∀ l : common.coordinates.levi common.J,
    sourceCharacter common.coordinates common.J common.rho common.irreducible l = 1
  frobenius : OriginalHarishChandraFrobeniusRootInputR29.Input common.coordinates
    (standardGeometry common.coordinates
      (original_geometry common.coordinates common.structural common.rootTransport common.levi))
    common.J common.support common.rho common.irreducible common.cuspidal
    common.unipotents common.omega 1

/-- Reuse the original toral proof on the same fixed group and character. -/
theorem toral_relation (D : Toral F0 L G sigma f hf p chi) :
    OrdinaryFieldOriginalRealizationR43.Conclusion (pointEnd L sigma) f hf chi := by
  let C := D.common
  exact OrdinaryFieldOriginalRealizationR43.toral_original_realization
    (F0 := F0) (L := L) (G := G) (sigma := sigma) (hLang := C.lang)
    (hDomain := C.domain) (f := f) (hf := hf) (A := C.automorphisms)
    (C := C.coordinates) (hstruct := C.structural) (hroot := C.rootTransport)
    (hlevi := C.levi) (hconnected := C.connected) (hproduct := C.product)
    (htwo := C.two) (hunramified := C.unramified) (hequal := C.equalDegree)
    (hG1 := C.geometry1) (hG2 := C.geometry2) (F := C.fieldAction) (hphi := C.action_eq)
    (J := C.J) (hJ := C.support) (rho := C.rho) (hirr := C.irreducible)
    (hcusp := C.cuspidal) (hAmbient := C.ambientBrauer) (hHP := C.parabolicBrauer)
    (hHL := C.leviBrauer) (chi := chi) (hocc := C.occurrence)
    (K := C.K) (hKeq := C.field_eq) (hlambdaK := C.lambda_field)
    (hchiK := C.chi_field) (hK := C.cyclotomic) (hI := C.contains_i)
    (hinv := C.invariant) (hBH := C.subgroupBrauer) (Fp := C.Fp) (E := C.E)
    (hquad := C.quadratic) (hcard := C.prime_card) (hsubsystem := C.prime_subsystem)
    (UG := C.unipotents) (omegaG := C.omega) (hcompletion := C.completion)
    D.trivial D.frobenius


attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

/-- The exact all-place family type, named to avoid repeated unfolding during
dependent structure elaboration. This is raw cohomology, not a conclusion. -/
def UniformDataType (common : Common F0 L G sigma f hf p chi)
    {H0 : Type} [Group H0] [Finite H0]
    (quotient : common.coordinates.levi common.J →* H0)
    (quotientAction : MulAut H0) (quotientCharacter : Irr H0)
    (quotientInput : OriginalAdjointQuotientInputR29.Input phi
      (common.coordinates.levi common.J)
      ((literalFieldAction common.coordinates common.fieldAction phi common.action_eq).levi_map common.J)
      quotient quotientAction
      (sourceCharacter common.coordinates common.J common.rho common.irreducible) quotientCharacter)
    (fullScalar : (sourceCharacter common.coordinates common.J common.rho common.irreducible).fieldˣ)
    (q0 : common.Kˣ) :=
  ∀ (alpha : cyclotomicClosureˣ)
    (v : Places phi common.K common.cyclotomic common.contains_i alpha),
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    CuspidalSignedFrobeniusFamilyR29.Data
      (v.adicCompletion (baseField phi common.K common.cyclotomic common.contains_i alpha))
      H0 quotientAction f
      (Units.map (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
        phi common.K common.cyclotomic common.contains_i alpha v).toMonoidHom
        (Units.map (RingHom.toMonoidHom (AlgHom.toRingHom
          (IntermediateField.inclusion common.lambda_field))) fullScalar))
      (Units.map (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
        phi common.K common.cyclotomic common.contains_i alpha v).toMonoidHom q0)
      (OriginalAdjointLocalValuesR29.localValues phi (common.coordinates.levi common.J)
        ((literalFieldAction common.coordinates common.fieldAction phi common.action_eq).levi_map common.J)
        quotient quotientAction
        (sourceCharacter common.coordinates common.J common.rho common.irreducible)
        quotientCharacter quotientInput common.K common.lambda_field
        (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
          phi common.K common.cyclotomic common.contains_i alpha v))

/-- The same all-place coefficient comparison, named without changing it. -/
def UniformComparisonType (common : Common F0 L G sigma f hf p chi) :=
  ∀ (alpha : cyclotomicClosureˣ)
    (v : Places phi common.K common.cyclotomic common.contains_i alpha),
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    ∀ (j : cyclotomicClosure →ₐ[ℚ]
      (originalModels phi common.K common.cyclotomic common.contains_i alpha (common.completion alpha) v).closure),
    (∀ x : coefficientField phi common.K common.cyclotomic common.contains_i alpha,
      j (IntermediateField.inclusion
        (finiteAmbient phi common.K common.cyclotomic common.contains_i alpha).toAmbient.field_le_closure x) =
        (originalModels phi common.K common.cyclotomic common.contains_i alpha
          (common.completion alpha) v).coefficientEmbedding x) →
    CyclotomicVirtualTraceComparisonInputR29.Input (carrier phi (common.coordinates.levi common.J) 1)
      (originalModels phi common.K common.cyclotomic common.contains_i alpha
        (common.completion alpha) v).closure j

set_option maxHeartbeats 600000 in
/-- The nontoral branch retains the actual adjoint quotient, scalar and
cohomology family over every required finite place. No extension is supplied. -/
structure Nontoral (common : Common F0 L G sigma f hf p chi) where
  lowerBrauer : BrauerRealisationInput
    (Subgroup.subgroupOf (lower phi (common.coordinates.levi common.J))
      (carrier phi (common.coordinates.levi common.J) 1))
  quotientBrauer : letI := lowerNormal phi (common.coordinates.levi common.J) 1 ((literalFieldAction common.coordinates common.fieldAction phi common.action_eq).levi_map common.J) (Subgroup.one_mem _)
    BrauerRealisationInput (carrier phi (common.coordinates.levi common.J) 1 ⧸
      Subgroup.subgroupOf (lower phi (common.coordinates.levi common.J))
        (carrier phi (common.coordinates.levi common.J) 1))
  H0 : Type
  [groupH0 : Group H0]
  [finiteH0 : Finite H0]
  quotient : common.coordinates.levi common.J →* H0
  quotientAction : MulAut H0
  quotientCharacter : Irr H0
  quotientInput : OriginalAdjointQuotientInputR29.Input phi
    (common.coordinates.levi common.J)
    ((literalFieldAction common.coordinates common.fieldAction phi common.action_eq).levi_map common.J)
    quotient quotientAction
    (sourceCharacter common.coordinates common.J common.rho common.irreducible) quotientCharacter
  fullScalar : (sourceCharacter common.coordinates common.J common.rho common.irreducible).fieldˣ
  q0 : common.Kˣ
  q0_value : (q0 : common.K) = (p : common.K) ^ f
  exponent : ℤ
  xi : ℂ
  xi_power : xi ^ 12 = 1
  scalar_value : (((fullScalar :
    (sourceCharacter common.coordinates common.J common.rho common.irreducible).field) : ℂ)) =
    xi * ((q0 : common.K) : ℂ) ^ exponent
  frobenius : OriginalHarishChandraFrobeniusRootInputR29.Input common.coordinates
    (standardGeometry common.coordinates
      (original_geometry common.coordinates common.structural common.rootTransport common.levi))
    common.J common.support common.rho common.irreducible common.cuspidal
    common.unipotents common.omega xi

attribute [instance] Nontoral.groupH0 Nontoral.finiteH0

/-- Reuse the original nontoral construction, retaining its order-twelve
faithful lower character as well as the full-stabilizer relation. -/
theorem nontoral_relation (C : Common F0 L G sigma f hf p chi)
    (D : Nontoral F0 L G sigma f hf p chi C)
    (uniformData : UniformDataType F0 L G sigma f hf p chi C
      D.quotient D.quotientAction D.quotientCharacter D.quotientInput D.fullScalar D.q0)
    (uniformCompare : UniformComparisonType F0 L G sigma f hf p chi C) :
    OrdinaryFieldOriginalRealizationR43.Conclusion (pointEnd L sigma) f hf chi := by
  exact OrdinaryFieldOriginalRealizationR43.nontoral_original_realization
    (F0 := F0) (L := L) (G := G) (sigma := sigma) (hLang := C.lang)
    (hDomain := C.domain) (f := f) (hf := hf) (A := C.automorphisms)
    (C := C.coordinates) (hstruct := C.structural) (hroot := C.rootTransport)
    (hlevi := C.levi) (hconnected := C.connected) (hproduct := C.product)
    (htwo := C.two) (hunramified := C.unramified) (hequal := C.equalDegree)
    (hG1 := C.geometry1) (hG2 := C.geometry2) (F := C.fieldAction) (hphi := C.action_eq)
    (J := C.J) (hJ := C.support) (rho := C.rho) (hirr := C.irreducible)
    (hcusp := C.cuspidal) (hAmbient := C.ambientBrauer) (hHP := C.parabolicBrauer)
    (hHL := C.leviBrauer) (chi := chi) (hocc := C.occurrence)
    (K := C.K) (hKeq := C.field_eq) (hlambdaK := C.lambda_field)
    (hchiK := C.chi_field) (hK := C.cyclotomic) (hI := C.contains_i)
    (hinv := C.invariant) (hBH := C.subgroupBrauer) (Fp := C.Fp) (E := C.E)
    (hquad := C.quadratic) (hcard := C.prime_card) (hsubsystem := C.prime_subsystem)
    (UG := C.unipotents) (omegaG := C.omega) (hcompletion := C.completion)
    (hNL := D.lowerBrauer) (hQL := D.quotientBrauer)
    (pi := D.quotient) (psi := D.quotientAction) (thetaH := D.quotientCharacter)
    (hquot := D.quotientInput) (bLambda := D.fullScalar) (q0 := D.q0)
    (hq := D.q0_value) (a := D.exponent) (xi := D.xi) (hxi := D.xi_power)
    (hfull := D.scalar_value) (hFrob := D.frobenius) uniformData uniformCompare

end Feit.OrdinaryFieldOriginalInputsR54
