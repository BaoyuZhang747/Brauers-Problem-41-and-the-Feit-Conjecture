import Feit.CarterCyclotomicCommonReturnR22
import Feit.CoinducedCentralScalarsR22

/-! The exact common-return witness is retained as a field. A uniform scalar
law applies to every extension of its SAME primitive range, hence to the
extension already selected in its original property. The normal central
subgroup center(G) intersect Levi is used literally; no full ambient
centralizer containment, outer-faithfulness or new normalization is assumed. -/
noncomputable section
open scoped Classical TensorProduct

namespace Feit.CarterNormalCentralScalarsR22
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

/-- Uniform scalar attachment at the exact index of the original witness.
The original property, including every response and fixed coordinate model,
is kept by `Witness.original`; no existential extension is selected again. -/
def ScalarProperty
    (original : CarterCyclotomicCommonReturnR22.Witness
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η) : Prop :=
  letI : Nonempty (Fin d) := CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
  letI : Algebra K cyclotomicClosure :=
    (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
  let i := original.index
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let pn := fun i : ι × ι => n i.1 × n i.2
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
  let ei := rationalImage pn (eH.trans ET) (RK) alphaH i (j0 i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : Module K (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
  letI : FiniteDimensional K (Range (RK) ei) :=
    FiniteDimensional.of_injective (rangeEmbedding (RK) ei)
      (rangeEmbedding_injective (RK) ei)
  let τi := rangeRepresentation (RK) ei
  let scalarK := CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)
  let scalarCl := (Units.map (algebraMap K cyclotomicClosure).toMonoidHom).comp scalarK
  ∀ (R : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) (Range (RK) ei)),
    (∀ g, R (SemidirectProduct.inl g) = τi g) →
    ∀ (eη : Representation.Equiv η.realization.representation
      (IntegralReduction.baseChange (k := ℂ) τi)),
    let Rη := CyclicComplexConstituentExtensionR20.extension
      F.phi R τi η.realization.representation eη
    let upper := RepresentationHomBaseChangeR2.coordinates
      (IntegralReduction.baseChange (k := cyclotomicClosure) R)
    let lower := RepresentationHomBaseChangeR2.coordinates
      (IntegralReduction.baseChange (k := cyclotomicClosure) (FM).representation)
    ∀ z : (Subgroup.center G ⊓ C.levi J : Subgroup G),
      (rhoK) ⟨z.val, z.property.2⟩ = (scalarK z : K) • (1 : Module.End K (Fin d → K)) ∧
      hasScalar (RK) z.val (scalarK z : K) ∧
      τi z.val = (scalarK z : K) • (1 : Module.End K (Range (RK) ei)) ∧
      R (SemidirectProduct.inl z.val) =
        (scalarK z : K) • (1 : Module.End K (Range (RK) ei)) ∧
      rho ⟨z.val, z.property.2⟩ =
        algebraMap K ℂ (scalarK z : K) • (1 : Module.End ℂ (Fin d → ℂ)) ∧
      Rη (SemidirectProduct.inl z.val) =
        algebraMap K ℂ (scalarK z : K) • (1 : Module.End ℂ (Fin η.realization.dimension → ℂ)) ∧
      Xi (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩) =
        algebraMap K ℂ (scalarK z : K) • (1 : Module.End ℂ (Fin d → ℂ)) ∧
      upper (SemidirectProduct.inl z.val) = (scalarCl z : cyclotomicClosure) • 1 ∧
      lower (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩) =
        (scalarCl z : cyclotomicClosure) • 1

structure Witness where
  original : CarterCyclotomicCommonReturnR22.Witness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W n mat param Psi s eH eA j0 η
  scalars : ScalarProperty C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W n mat param Psi s eH eA j0 η original

theorem scalar_property
    (original : CarterCyclotomicCommonReturnR22.Witness
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η) :
    ScalarProperty C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η original := by
  letI : Nonempty (Fin d) := CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
  letI : Algebra K cyclotomicClosure :=
    (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
  let i := original.index
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let pn := fun i : ι × ι => n i.1 × n i.2
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
  let ei := rationalImage pn (eH.trans ET) (RK) alphaH i (j0 i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : Module K (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
  letI : FiniteDimensional K (Range (RK) ei) :=
    FiniteDimensional.of_injective (rangeEmbedding (RK) ei)
      (rangeEmbedding_injective (RK) ei)
  let τi := rangeRepresentation (RK) ei
  let scalarK := CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)
  let scalarCl := (Units.map (algebraMap K cyclotomicClosure).toMonoidHom).comp scalarK
  intro R hrest eη Rη upper lower z
  have hs := CoinducedCentralScalarsR22.source_scalar (K).subtype (C.levi J) (rhoK) z
  let split := (hg).full b J hJ
  have hp : ∀ l : C.levi J,
      split.projection (Subgroup.inclusion (show C.levi J ≤ C.parabolic b J from le_sup_left) l) = l := by
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := split.normal
    exact ParabolicLeviProjectionR13.projection_levi
      (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right split.disjoint split.product
  have hc := CoinducedCentralScalarsR22.coind_scalar (K).subtype
    (C.parabolic b J) (C.levi J) le_sup_left split.projection hp (rhoK) z
  let emb : Representation.IntertwiningMap τi (RK) :=
    { toLinearMap := rangeEmbedding (RK) ei
      isIntertwining' g := LinearMap.ext (rangeEmbedding_action (RK) ei g) }
  have ht := CoinducedCentralScalarsR22.scalar_of_injective_intertwiner
    emb (rangeEmbedding_injective (RK) ei) z.val (scalarK z : K) hc
  have hR : R (SemidirectProduct.inl z.val) =
      (scalarK z : K) • (1 : Module.End K (Range (RK) ei)) := (hrest z.val).trans ht
  have hsourceC := CoinducedCentralScalarsR22.baseChange_scalar (rho := (rhoK)) ℂ
    ⟨z.val, z.property.2⟩ (scalarK z : K) hs
  have hrho := CoinducedCentralScalarsR22.scalar_of_equiv
    ((CyclicLiftFiniteCyclotomicModelR16.lowerComparison F.phi (C.levi J)
      (C.representative u) rho Xi hext hirr hB).trans
      (IntegralReduction.coordinateBaseChangeEquiv (F := ℂ) (rhoK)).symm)
    ⟨z.val, z.property.2⟩ (algebraMap K ℂ (scalarK z : K)) hsourceC
  have hτC := CoinducedCentralScalarsR22.baseChange_scalar (rho := τi) ℂ
    z.val (scalarK z : K) ht
  have hη := CoinducedCentralScalarsR22.scalar_of_equiv eη
    z.val (algebraMap K ℂ (scalarK z : K)) hτC
  have hRη : Rη (SemidirectProduct.inl z.val) =
      algebraMap K ℂ (scalarK z : K) • (1 : Module.End ℂ (Fin η.realization.dimension → ℂ)) :=
    (CyclicComplexConstituentExtensionR20.extension_inl
      F.phi R τi η.realization.representation eη hrest z.val).trans hη
  have hXi := (hext ⟨z.val, z.property.2⟩).trans hrho
  have hlower : (FM).representation
      (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩) =
      (scalarK z : K) • (1 : Module.End K (Fin d → K)) := hs
  have hupperCl := CoinducedCentralScalarsR22.coordinates_scalar
    (SemidirectProduct.inl z.val) (algebraMap K cyclotomicClosure (scalarK z : K))
    (CoinducedCentralScalarsR22.baseChange_scalar cyclotomicClosure
      (SemidirectProduct.inl z.val) (scalarK z : K) hR)
  have hlowerCl := CoinducedCentralScalarsR22.coordinates_scalar
    (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩)
    (algebraMap K cyclotomicClosure (scalarK z : K))
    (CoinducedCentralScalarsR22.baseChange_scalar cyclotomicClosure
      (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩)
      (scalarK z : K) hlower)
  exact ⟨hs, hc, ht, hR, hrho, hRη, hXi, hupperCl, hlowerCl⟩

theorem nonempty_witness
    (hw : Nonempty (CarterCyclotomicCommonReturnR22.Witness
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η)) :
    Nonempty (Witness C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η) := by
  obtain ⟨original⟩ := hw
  exact ⟨⟨original, scalar_property C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W n mat param Psi s eH eA j0 η original⟩⟩

end Feit.CarterNormalCentralScalarsR22
