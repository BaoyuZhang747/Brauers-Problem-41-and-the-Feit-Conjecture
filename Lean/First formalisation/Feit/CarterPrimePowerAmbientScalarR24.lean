import Feit.CarterNormalCentralizerScalarPropertyR23
import Feit.CarterPrimePowerFieldCentralizerR23
import Feit.CarterFiniteModelComparisonActionR23
import Feit.CarterFiniteModelExtensionComparisonR18

/-! In the explicit defining-prime-power order branch, the SAME retained
scalar witness gives the actual original ambient composite scalar. The cyclic
coordinate is proved trivial, and the SAME W.extension comparison forces the
corrected operator power to be one. No terminal scalar or period is supplied.
This is independent of the failed general nontrivial-coordinate modules. -/
noncomputable section
open scoped Classical TensorProduct

namespace Feit.CarterPrimePowerAmbientScalarR24

private theorem generator_pow_eq_one_of_right_eq_one
    {G : Type*} [Group G] (phi : MulAut G) (g : G) (m : ℕ)
    (hr : (SemidirectProduct.inl g *
      (CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m).right = 1) :
    (CyclicAutomorphismRepresentationR14.generatorElement phi) ^ m = 1 := by
  have ha : CyclicAutomorphismAmbient.generatorAut phi ^ m = 1 := by
    simpa only [CyclicAutomorphismRepresentationR14.generatorElement, ← map_pow,
      SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul] using hr
  change (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut phi) :
    CyclicAutomorphismAmbient.Ambient phi) ^ m = 1
  rw [← map_pow, ha, map_one]

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17


open RationalHeckeCornerR2 RepresentationIdempotentCornerR2

private def hasScalar {K G V : Type*} [Field K] [Monoid G]
    [AddCommGroup V] [Module K V] (rho : Representation K G V)
    (g : G) (a : K) : Prop :=
  rho g = a • (1 : Module.End K V)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

local instance originalFiniteDimensional : FiniteDimensional K CP := by
  dsimp only [CarterOriginalCoefficientPeriodR16.space]
  infer_instance

local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


local instance lowerAbsolutelyIrreducible : Representation.IsIrreducible
    (coordinateScalarExtension (K).subtype (rhoK)) :=
  CyclicLiftFiniteCyclotomicModelR16.lower_absolutely_irreducible
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB

/-- The canonical original coinduced and lower scalars, before any
constituent or range selection. This is the same commonCharacter used in
the existing uniform scalar witness. -/
theorem source_scalar_pair (z : (Subgroup.center G ⊓ C.levi J : Subgroup G)) :
    letI : Nonempty (Fin d) :=
      CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
    let scalarK := CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)
    hasScalar (RK) z.val (scalarK z : K) ∧
      Xi (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩) =
        algebraMap K ℂ (scalarK z : K) • (1 : Module.End ℂ (Fin d → ℂ)) := by
  letI : Nonempty (Fin d) := CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
  let scalarK := CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)
  let split := (hg).full b J hJ
  have hp : ∀ l : C.levi J,
      split.projection (Subgroup.inclusion (show C.levi J ≤ C.parabolic b J from le_sup_left) l) = l := by
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := split.normal
    exact ParabolicLeviProjectionR13.projection_levi
      (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right split.disjoint split.product
  have hs := CoinducedCentralScalarsR22.source_scalar (K).subtype (C.levi J) (rhoK) z
  have hRK := CoinducedCentralScalarsR22.coind_scalar (K).subtype
    (C.parabolic b J) (C.levi J) le_sup_left split.projection hp (rhoK) z
  have hsourceC := CoinducedCentralScalarsR22.baseChange_scalar (rho := (rhoK)) ℂ
    ⟨z.val, z.property.2⟩ (scalarK z : K) hs
  have hrho := CoinducedCentralScalarsR22.scalar_of_equiv
    ((CyclicLiftFiniteCyclotomicModelR16.lowerComparison F.phi (C.levi J)
      (C.representative u) rho Xi hext hirr hB).trans
      (IntegralReduction.coordinateBaseChangeEquiv (F := ℂ) (rhoK)).symm)
    ⟨z.val, z.property.2⟩ (algebraMap K ℂ (scalarK z : K)) hsourceC
  exact ⟨hRK, (hext ⟨z.val, z.property.2⟩).trans hrho⟩

variable (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  {ι L : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (mat : CoxeterMatrix L) (param : L → ℚ)
  (Psi : CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat
    (fun i => (param i : (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))]
    Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))
  (s : ℚ)
  (eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
    (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
      CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)))
  (eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
    StandardMatrixProductCornerR2.MatrixProduct («K» := ℚ) n)
  (j0 : ∀ i : ι × ι, n i.1 × n i.2) (η : Irr G)

local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "cmp" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
local notation "DC" => CarterOriginalCorrectedPeriodR16.corrected C
  (And.left (And.right (And.right (And.right (And.right hstruct)))))
  (hroot hstruct) (hg) F J hJ u hu rho Xi hext W.extension.z
local notation "gen" => CyclicAutomorphismRepresentationR14.generatorElement F.phi

/-- The ambient composite and the literal lower value have the SAME scalar.
The numerical prime-power branch is explicit; no choice of W, extension,
normalization or constituent comparison is made. -/
theorem ambient_composite_scalar
    (hproduct : ReducedWordProductSignature C p)
    (w : CarterNormalCentralScalarsR22.Witness
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η)
    (primeExponent : ℕ) (hprime : orderOf F.phi = p ^ primeExponent)
    (g : G) (m : ℕ)
    (hc : SemidirectProduct.inl g * (gen) ^ m ∈
      Subgroup.centralizer (CyclicAutomorphismAmbient.normal F.phi :
        Set (CyclicAutomorphismAmbient.Ambient F.phi))) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    letI : Nonempty (Fin d) :=
      CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
    ∃ z : (Subgroup.center G ⊓ C.levi J : Subgroup G), z.val = g ∧
      (RC g).comp ((DC) ^ m) =
        algebraMap K ℂ ((CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)) z : K) • (1 : Module.End ℂ
          (CarterOriginalCoefficientPeriodR16.space C (hg) J hJ rho)) ∧
      ∃ hcL : SemidirectProduct.inl g * (gen) ^ m ∈
          CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u),
        Xi ⟨SemidirectProduct.inl g * (gen) ^ m, hcL⟩ =
          algebraMap K ℂ ((CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)) z : K) • (1 : Module.End ℂ (Fin d → ℂ)) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  letI : Nonempty (Fin d) := CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
  let c : CyclicAutomorphismAmbient.Ambient F.phi := SemidirectProduct.inl g * (gen) ^ m
  have hr : c.right = 1 := CarterPrimePowerFieldCentralizerR23.centralizer_right_eq_one
    C hstruct hproduct pin F primeExponent hprime c hc
  have hgp : (gen) ^ m = 1 := generator_pow_eq_one_of_right_eq_one F.phi g m hr
  have hcg : SemidirectProduct.inl g = c := by
    dsimp only [c]
    rw [hgp, mul_one]
  obtain ⟨z, hz, hzl⟩ := CarterNormalCentralizerR22.centralizer_trivial_right
    C hstruct hproduct pin F.phi J (C.representative u) c hc hr
  have hzg : z.val = g := SemidirectProduct.inl_injective (hz.trans hcg.symm)
  have hs := source_scalar_pair C hstruct hroot hlevi F J hJ u rho hirr Xi hext hB z
  have hRK := hs.1
  have hbase := CoinducedCentralScalarsR22.baseChange_scalar (rho := (RK)) ℂ
    z.val ((CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)) z : K) hRK
  have hRC := CoinducedCentralScalarsR22.scalar_of_equiv
    (CarterFiniteModelComparisonActionR23.representationEquiv
      C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ).symm
    z.val (algebraMap K ℂ ((CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)) z : K)) hbase
  have hE : (W.extension.E (gen)) ^ m = 1 := by
    rw [← map_pow, hgp, map_one]
  have hcmp : (cmp).conjRingEquiv ((W.extension.E (gen)).baseChange ℂ) = (DC) :=
    CarterFiniteModelExtensionComparisonR18.extension_generator
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W.extension
  have hDC : (DC) ^ m = 1 := by
    rw [← hcmp, ← map_pow, ← LinearMap.baseChange_pow, hE,
      LinearMap.baseChange_one, map_one]
  have hcL : c ∈ CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u) :=
    hzl ▸ (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩).property
  refine ⟨z, hzg, ?_, hcL, ?_⟩
  · rw [hDC]
    change (RC) g = _
    simpa only [hzg] using hRC
  · have hl : lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩ =
        ⟨c, hcL⟩ := Subtype.ext hzl
    rw [← hl]
    exact hs.2

end Feit.CarterPrimePowerAmbientScalarR24
