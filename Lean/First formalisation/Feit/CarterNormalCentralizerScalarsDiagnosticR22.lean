import Feit.CarterNormalCentralScalarsR22
import Feit.CarterNormalCentralizerR22
import Mathlib.Tactic.Trace

/-! On the same scalar witness, the original normal-coordinate branch of
the ambient centralizer has derived lower membership and a common scalar.
The full centralizer and the nontrivial-coordinate branch remain separate. -/
noncomputable section
open scoped Classical TensorProduct

namespace Feit.CarterNormalCentralizerScalarsDiagnosticR22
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

private theorem select_five {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop}
    (h : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9) :
    P4 ∧ P6 ∧ P7 ∧ P8 ∧ P9 :=
  ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private theorem transport_exists {A Z : Type*} {Q : A → Prop}
    (a : Z → A) (l : Z → {x // Q x}) (P : A → {x // Q x} → Z → Prop)
    (c : A) (h : ∃ z, a z = c ∧ (l z).val = c)
    (hP : ∀ z, P (a z) (l z) z) :
    ∃ z, a z = c ∧ ∃ hc : Q c, P c ⟨c, hc⟩ z := by
  obtain ⟨z, hz, hl⟩ := h
  have hq : Q c := hl ▸ (l z).property
  have he : l z = ⟨c, hq⟩ := Subtype.ext hl
  refine ⟨z, hz, hq, ?_⟩
  have hp := hP z
  rw [hz, he] at hp
  exact hp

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

/-- The same scalar attachment on the literal normal-coordinate centralizer
branch. The lower element is the very same ambient element, with its membership
derived from the original Carter geometry. -/
set_option diagnostics true in
theorem scalar_on_trivial_right
    (hproduct : ReducedWordProductSignature C p)
    (w : CarterNormalCentralScalarsR22.Witness
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η) :
    letI : Nonempty (Fin d) := CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
    letI : Algebra K cyclotomicClosure :=
      (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
    let i := w.original.index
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
      ∀ c : CyclicAutomorphismAmbient.Ambient F.phi,
        c ∈ Subgroup.centralizer (CyclicAutomorphismAmbient.normal F.phi :
          Set (CyclicAutomorphismAmbient.Ambient F.phi)) → c.right = 1 →
        ∃ z : (Subgroup.center G ⊓ C.levi J : Subgroup G),
          SemidirectProduct.inl z.val = c ∧
          ∃ hcL : c ∈ CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u),
            R c = (scalarK z : K) • (1 : Module.End K (Range (RK) ei)) ∧
            Rη c = algebraMap K ℂ (scalarK z : K) •
              (1 : Module.End ℂ (Fin η.realization.dimension → ℂ)) ∧
            Xi ⟨c, hcL⟩ = algebraMap K ℂ (scalarK z : K) •
              (1 : Module.End ℂ (Fin d → ℂ)) ∧
            upper c = (scalarCl z : cyclotomicClosure) • 1 ∧
            lower ⟨c, hcL⟩ = (scalarCl z : cyclotomicClosure) • 1 := by
  trace "NORMAL_SCALAR_STAGE_01_ENTRY"
  letI : Nonempty (Fin d) := CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
  letI : Algebra K cyclotomicClosure :=
    (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
  let i := w.original.index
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
  trace "NORMAL_SCALAR_STAGE_02_NATIVE_LETS"
  intro R hrest eη Rη upper lower c hc hr
  trace "NORMAL_SCALAR_STAGE_03_ARGUMENTS"
  let scalarAt := fun (a : CyclicAutomorphismAmbient.Ambient F.phi)
      (l : CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
      (z : (Subgroup.center G ⊓ C.levi J : Subgroup G)) =>
    R a = (scalarK z : K) • (1 : Module.End K (Range (RK) ei)) ∧
    Rη a = algebraMap K ℂ (scalarK z : K) •
      (1 : Module.End ℂ (Fin η.realization.dimension → ℂ)) ∧
    Xi l = algebraMap K ℂ (scalarK z : K) •
      (1 : Module.End ℂ (Fin d → ℂ)) ∧
    upper a = (scalarCl z : cyclotomicClosure) • 1 ∧
    lower l = (scalarCl z : cyclotomicClosure) • 1
  trace "NORMAL_SCALAR_STAGE_04_SCALAR_PREDICATE"
  have hgeo := CarterNormalCentralizerR22.centralizer_trivial_right
    C hstruct hproduct pin F.phi J (C.representative u) c hc hr
  trace "NORMAL_SCALAR_STAGE_05_GROUP_WITNESS"
  have hscalar : ∀ z : (Subgroup.center G ⊓ C.levi J : Subgroup G),
      scalarAt (SemidirectProduct.inl z.val)
        (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩) z :=
    fun z => select_five (w.scalars R hrest eη z)
  trace "NORMAL_SCALAR_STAGE_06_SCALAR_LAWS"
  exact transport_exists (fun z => SemidirectProduct.inl z.val)
    (fun z => lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩)
    scalarAt c hgeo hscalar
  trace "NORMAL_SCALAR_STAGE_07_TRANSPORT_CLOSED"

end Feit.CarterNormalCentralizerScalarsDiagnosticR22
