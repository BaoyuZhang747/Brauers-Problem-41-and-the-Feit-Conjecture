import Feit.CarterConnectedCentreFixedPairR28
import Feit.CarterOriginalPrescribedConstituentFieldR28
import Feit.CyclicLiftInvariantExtensionR31
import Feit.G2SplitOriginalGeometryR31
import Feit.CoinducedSupportedExtensionR16

/-! The fixed branch of the original split cubic series. The source power
formula, native relative A2 family and prescribed induced constituent are
retained. Source invariance, Xi, the cubic field, geometric premises and full
character inertia are deductions. The lower is the original Borel carrier.
The stronger preliminary rationality assertion is not inferred here. -/
noncomputable section
namespace Feit.G2SplitOriginalFixedPairR31
set_option Elab.async false
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open HeckePrescribedSplittingInputR28
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)

private theorem cubic_source_fixed {H : Type*} [Group H]
    (lam : H →* ℂˣ) (horder : orderOf lam = 3) (p : ℕ) (hp : p % 3 = 1)
    (a : H ≃* H) (ha : ∀ x, lam (a x) = lam x ^ p) :
    ∀ x, (linearCharacterRepresentation lam).character (a x) =
      (linearCharacterRepresentation lam).character x := by
  have hpow : lam ^ p = lam := by
    calc
      lam ^ p = lam ^ (p % orderOf lam) := (pow_mod_orderOf lam p).symm
      _ = lam := by rw [horder, hp]; exact pow_one lam
  intro x
  change (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character (a x) =
    (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character x
  simp only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  rw [ha]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (DFunLike.congr_fun hpow x)

variable {X0 : Type*} [Group X0] (sigma : X0 →* X0) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma f)]
  (Aut : G2OriginalIsolatedOddR29.FieldRecognition (automorphism sigma f hf) f)
  {I V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {P : RootPairing I ℚ V W} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups (fixed sigma f)} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hF : F.phi = automorphism sigma f hf)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 3)
  (T : Finset (V ⧸ C.rootSpan ∅))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) ∅ (linearCharacterRepresentation lam))
  (hlin : LinearIndependent ℚ (fun q : T => (q : V ⧸ C.rootSpan ∅)))
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base ∅) 1))

local notation "S" => fixed sigma f
local notation "rho" => linearCharacterRepresentation lam
local notation "hirr" => linearCharacterRepresentation_irreducible lam
local notation "hJ" => (Finset.empty_subset base.support)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) ∅ hJ rho
local notation "Z" => standardInflated C (geo) ∅ hJ rho
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (longest) ∅ rho T hT hlin

include Aut hF hconnected hproduct htwo hunramified hequal hG1 hG2 hlam
  hAmbient hHP in
/-- One matched realization for the prescribed constituent and full ordinary
inertia, with the exact cubic field of its original lower character. -/
theorem exists_original_fixed_pair
    (hp : p % 3 = 1) (_hq : Fintype.card k = p ^ f)
    (hFp : ∀ l : C.levi ∅,
      lam (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _) l) =
        lam l ^ p)
    (hcard : Fintype.card T = 2) (ha2 : ∀ i j : T, i ≠ j → M i j = 3)
    (A : T → IntertwiningMap R R) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
      ∅ hJ rho T hT hlin A param)
    {W0 : Type*} [Group W0] (cs : CoxeterSystem M W0) (a : T → ℕ)
    (hscope : WeylParameterScope cs (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput cs (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap R R)
    (hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i)
    (chi : Irr S)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character
      (chi : S → ℂ) ≠ 0) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field = cyclotomicField 3 := by
  classical
  letI : IsIrreducible rho := hirr
  have AF : G2OriginalIsolatedOddR29.FieldRecognition F.phi f := by
    rw [hF]
    exact Aut
  have hsource := cubic_source_fixed lam hlam p hp
    (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _)) hFp
  obtain ⟨Xi, hext⟩ := CyclicLiftInvariantExtensionR31.exists_representation
    F.phi (C.levi ∅) 1 (F.levi_map ∅) (Subgroup.one_mem _)
    f AF.order (map_one F.phi) (by simpa only [one_pow] using (C.levi ∅).one_mem)
    rho hirr hsource
  have hcusp : Cuspidal C ∅ rho := by
    intro J hJ0
    exact (Finset.not_ssubset_empty J hJ0).elim
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic base ∅)) (Z)).character =
      (R).character := Representation.char_iso
        (FiniteIndexInductionEquiv.equiv (C.parabolic base ∅) (Z))
  have hoc : characterInnerProduct (chi : S → ℂ) (R).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]
    exact hocc
  have hrational := G2SplitCubicConditionsR31.a2_rational_conditions (M) hcard ha2 a
  have hfield := (CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (longest) ∅ hJ rho T hT hlin
    A param hfamily cs a hscope hsplit fieldInput (Or.inr hrational)
    Phi hgenerator chi hoc).2
  have hsourceField : characterField (rho).character = cyclotomicField 3 :=
    G2SplitCubicConditionsR31.linear_field_eq_cyclotomic_three lam hlam
  obtain ⟨Xhat, U, hX, hinv, hU, hmultiple, hreturn, hmatched⟩ :=
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F ∅ hJ rho hirr hcusp Xi hext
      hAmbient hHP chi hocc
  letI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hproper := (G2SplitOriginalGeometryR31.borel_and_torus_proper
    C (hBN) (hproduct hstruct) (root) (hg) pin (longest) rho T hT).1
  have hsourceField' : (sourceCharacter C ∅ rho hirr).field = characterField (rho).character :=
    Irr.field_ofOrdinary _
  obtain ⟨Q0, hAlpha, hUpper, hLower⟩ := hmatched
    (G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot F.phi f AF)
    (G2SplitOriginalGeometryR31.center_eq_bot F.phi f AF) hproper
    (by rw [hsourceField']; exact hfield)
  have hstab : characterStabilizer chi = ⊤ :=
    G2OriginalIsolatedOddR29.stabilizer_eq_top F.phi f AF chi
      (hinv (generatorAut F.phi))
  let Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) := {
    ambient := Ambient F.phi
    normal := normal F.phi
    lower := carrier F.phi (C.parabolic base ∅) 1
    normalEquiv := (normalEquiv F.phi).symm
    actionGroup := conjugationImage (normal F.phi)
    pair := Q0
    action_image := (G2OriginalIsolatedOddR29.action_image F.phi f AF).trans hstab.symm }
  refine ⟨Q, ?_⟩
  change Q0.alpha.field = cyclotomicField 3
  rw [hAlpha, CarterOriginalNormalSourceCharacterR25.normalCharacter_field]
  exact hsourceField

#check exists_original_fixed_pair

end Feit.G2SplitOriginalFixedPairR31
