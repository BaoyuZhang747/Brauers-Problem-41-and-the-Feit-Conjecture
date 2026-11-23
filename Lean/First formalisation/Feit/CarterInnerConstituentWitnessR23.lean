import Feit.CarterConstituentWitnessR21

/-! Enriched fixed-model payload retaining the inner action of the SAME
correction B used to construct R. This definition does not strengthen an
arbitrary previously chosen witness; the additive constructor derives it. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterInnerConstituentWitnessR23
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

local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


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

/-- The actual all-constituent conclusion for the fixed model and splitting.
The original-data caller derives this from its single original family choice. -/
def ExtensionFamily : Prop :=
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  let E := W.extension.E
  let U := CarterFiniteModelGeneratorConjugacyR18.generatorUnit
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W.extension
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let line := CyclicLiftQuotientR14.transportedLine F.phi
    (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
    (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
  let alphaT :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
  let pn := fun i : ι × ι => n i.1 × n i.2
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
  let Phi := RationalHeckeCornerR2.matrixDecomposition pn ET (RK) alphaT
  ∀ {Vτ : Type*} [AddCommGroup Vτ] [Module K Vτ]
    (τ : Representation K G Vτ) [Representation.IsIrreducible τ]
    (f : Representation.IntertwiningMap τ (RK)), f ≠ 0 →
  ∃ k, ∃ t : Representation.Equiv τ
      (RationalHeckeCornerR2.rationalImage pn ET (RK) alphaT k (j0 k)).range.toRepresentation,
    k.1 = k.2 →
    ∃ B : (Matrix (pn k) (pn k) K)ˣ,
      ∃ b₀ : Matrix (pn k) (pn k) ℚ,
        B.val = b₀.map (algebraMap ℚ K) ∧ B ^ 4 = 1 ∧
        (∀ N : Matrix (pn k) (pn k) K,
          U.val.comp ((MatrixComponentRangeR14.component pn (RK) Phi k N).toLinearMap.comp U.inv) =
            (MatrixComponentRangeR14.component pn (RK) Phi k (B.val * N * B.inv)).toLinearMap) ∧
        ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) Vτ,
          Representation.IsIrreducible R ∧
          (∀ g, R (SemidirectProduct.inl g) = τ g) ∧
          (∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x)).val : CP) =
            U.val (MatrixComponentRangeR14.component pn (RK) Phi k B.inv ((t x).val : CP))) ∧
          ∀ (γ : K ≃+* K)
            (hfield : ∀ x : K, (x : ℂ) ∈ characterField rho.character → γ x = x),
            ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
              C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
              r horder hweyl E γ,
            ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom Vτ Vτ,
              RationalHeckeSemilinearR2.FixesRationalAction (RK) alphaT γ response.AC ∧
              (∀ x, ((t (Sτ x)).val : CP) = response.AC ((t x).val : CP)) ∧
              ∀ a x, Sτ (R a x) =
                (line response.nu
                  (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
                    R a (Sτ x)

def ConstituentProperty (i : ι × ι) : Prop :=
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  let E := W.extension.E
  let U := CarterFiniteModelGeneratorConjugacyR18.generatorUnit
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W.extension
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let line := CyclicLiftQuotientR14.transportedLine F.phi
    (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
    (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
  let alphaT :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
  let pn := fun i : ι × ι => n i.1 × n i.2
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
  let Phi := RationalHeckeCornerR2.matrixDecomposition pn ET (RK) alphaT
  let ei := rationalImage pn (eH.trans ET) (RK) alphaH i (j0 i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : Module K (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
  let τi := rangeRepresentation (RK) ei
  i.1 = i.2 ∧
  Nonempty (Representation.Equiv η.realization.representation
    (IntegralReduction.baseChange (k := ℂ) τi)) ∧
  ∃ t : Representation.Equiv τi
      (rationalImage pn ET (RK) alphaT i (j0 i)).range.toRepresentation,
  ∃ B : (Matrix (pn i) (pn i) K)ˣ,
    ∃ b₀ : Matrix (pn i) (pn i) ℚ,
      B.val = b₀.map (algebraMap ℚ K) ∧ B ^ 4 = 1 ∧
      (∀ N : Matrix (pn i) (pn i) K,
        U.val.comp ((MatrixComponentRangeR14.component pn (RK) Phi i N).toLinearMap.comp U.inv) =
          (MatrixComponentRangeR14.component pn (RK) Phi i (B.val * N * B.inv)).toLinearMap) ∧
      ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient F.phi)
          (Range (RK) ei),
        Representation.IsIrreducible R ∧
        (∀ g, R (SemidirectProduct.inl g) = τi g) ∧
        (∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x)).val : CP) =
          U.val (MatrixComponentRangeR14.component pn (RK) Phi i B.inv ((t x).val : CP))) ∧
        ∀ (γ : K ≃+* K)
          (hfield : ∀ x : K, (x : ℂ) ∈ characterField rho.character → γ x = x),
          ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
            C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
            r horder hweyl E γ,
          ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom
              (Range (RK) ei) (Range (RK) ei),
            RationalHeckeSemilinearR2.FixesRationalAction (RK) alphaT γ response.AC ∧
            (∀ x, ((t (Sτ x)).val : CP) = response.AC ((t x).val : CP)) ∧
            ∀ a x, Sτ (R a x) =
              (line response.nu
                (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
                  R a (Sτ x)

/-- A named result on the fixed original model, with no new choice of model,
realization or rational splitting. The property retains the full existential
extension, inner-action certificate and complete response payload. -/
structure ConstituentWitness where
  index : ι × ι
  property : ConstituentProperty C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η index

theorem nonempty_witness_iff :
    Nonempty (ConstituentWitness C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η) ↔
      ∃ i, ConstituentProperty C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η i := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.index, w.property⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩

end Feit.CarterInnerConstituentWitnessR23
