import Feit.CarterComplexConstituentWitnessR21
import Feit.CarterInnerConstituentWitnessR23
import Feit.CyclicComplexGeneratorPowerR23
import Feit.CyclicComplexComparisonInjectiveR23
import Feit.CyclicComplexPowerLawR23
import Feit.RationalConstituentGeneratorPowerCompR23
import Feit.CyclicComplexSemilinearReturnR20

/-! Retain the SAME B/inner-action/R prefix on the literal original complex
constituent, and derive its ambient generator-power comparison. The original
Q is identified by generatorUnit_map, and the rational power law is derived
from the retained B fourth power. All compatible return data is preserved. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterInnerComplexConstituentWitnessR23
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
local notation "CPC" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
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

private def responseFixes {A : Type*} [Semiring A] [Algebra ℚ A]
    (E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) CP)
    (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap (RK) (RK))
    (γ : K ≃+* K) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl E γ → Prop :=
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  fun response => RationalHeckeSemilinearR2.FixesRationalAction (RK) alpha γ response.AC

private def returnProperty {A Vτ Vη : Type*}
    [Semiring A] [Algebra ℚ A] [AddCommGroup Vτ] [Module K Vτ]
    [AddCommGroup Vη] [Module ℂ Vη]
    (E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) CP)
    (alphaT : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap (RK) (RK))
    (R : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) Vτ)
    (Rη : Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi) Vη)
    (eη : Vη ≃ₗ[ℂ] ℂ ⊗[K] Vτ) (jmap : Vτ →ₗ[K] CP) : Prop :=
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  let line := CyclicLiftQuotientR14.transportedLine (Z := Kˣ) F.phi
    (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
    (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
  ∀ (γ : K ≃+* K)
    (hfield : ∀ x : K, (x : ℂ) ∈ characterField rho.character → γ x = x),
    ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl E γ,
    ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom
        Vτ Vτ,
      responseFixes C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl E alphaT γ response ∧
      (∀ x, jmap (Sτ x) = response.AC (jmap x)) ∧
      (∀ a x, Sτ (R a x) =
        (line response.nu
          (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
            R a (Sτ x)) ∧
      ∀ (σ : ℂ ≃+* ℂ)
        (hcompat : ∀ c : K, σ (algebraMap K ℂ c) = algebraMap K ℂ (γ c)),
        let Sη := CyclicComplexSemilinearReturnR20.conjugateTensor
          eη γ σ hcompat Sτ
        (∀ (c : ℂ) (v : Vτ),
          Sη (eη.symm (c ⊗ₜ[K] v)) = eη.symm (σ c ⊗ₜ[K] Sτ v)) ∧
        ∀ a x, Sη (Rη a x) =
          algebraMap K ℂ (line response.nu
            (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
              Rη a (Sη x)

def Property (i : ι × ι) : Prop :=
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  let E := W.extension.E
  let U := CarterFiniteModelGeneratorConjugacyR18.generatorUnit
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W.extension
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let line := CyclicLiftQuotientR14.transportedLine (Z := Kˣ) F.phi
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
  ∃ eη : Representation.Equiv η.realization.representation
    (IntegralReduction.baseChange (k := ℂ) τi),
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
        let Rη := CyclicComplexConstituentExtensionR20.extension
          F.phi R τi η.realization.representation eη
        let jmap : Range (RK) ei →ₗ[K] CP :=
          CyclicComplexComparisonInjectiveR23.rangeMap
            («K» := K) (V := Range (RK) ei) (V₀ := CP)
            (rationalImage pn ET (RK) alphaT i (j0 i)).range.toSubmodule
            t.toLinearEquiv
        let cmp := CarterFiniteModelGeneratorComparisonR18.comparison
          C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
        let q := CyclicComplexGeneratorPowerR23.comparisonMap jmap eη.toLinearEquiv cmp
        Representation.IsIrreducible Rη ∧
        (∀ g, Rη (SemidirectProduct.inl g) = η.realization.representation g) ∧
        (∀ x, Rη (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x =
          eη.symm ((R (CyclicAutomorphismRepresentationR14.generatorElement F.phi)).baseChange ℂ
            (eη x))) ∧
        (∀ (a : ℂ) (v : Range (RK) ei),
          Rη (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
            (eη.symm (a ⊗ₜ[K] v)) =
          eη.symm (a ⊗ₜ[K]
            R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) v)) ∧
        (∀ (Q : (Module.End ℂ CPC)ˣ)
          (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
            (hroot hstruct) (hg) F J hJ u hu rho Xi hext W.extension.z),
          CyclicComplexPowerLawR23.Holds q Rη
            (CyclicAutomorphismRepresentationR14.generatorElement F.phi) Q.val) ∧
        returnProperty C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
          r horder hweyl E alphaT R Rη eη.toLinearEquiv jmap

/-- The same selected B/R and complex extension, with its derived power law
and all compatible returns. An old witness lacking innerness is not upgraded. -/
structure Witness where
  index : ι × ι
  property : Property C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W n mat param Psi s eH eA j0 η index

private theorem exists_pair_with_suffix {A : Sort*} {B : A → Sort*}
    {P Q R S : ∀ a, B a → Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b)
    (hs : ∀ a b, R a b → S a b) :
    ∃ a b, P a b ∧ Q a b ∧ R a b ∧ S a b := by
  obtain ⟨a, b, hP, hQ, hR⟩ := h
  exact ⟨a, b, hP, hQ, hR, hs a b hR⟩

theorem nonempty_witness
    (hw : Nonempty (CarterInnerConstituentWitnessR23.ConstituentWitness
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η)) :
    Nonempty (Witness C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  obtain ⟨w⟩ := hw
  let i := w.index
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let alphaT :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
  let pn := fun i : ι × ι => n i.1 × n i.2
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
  let ei := rationalImage pn (eH.trans ET) (RK) alphaH i (j0 i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : Module K (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
  let τi := rangeRepresentation (RK) ei
  let U := CarterFiniteModelGeneratorConjugacyR18.generatorUnit
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W.extension
  have hi := w.property
  obtain ⟨hdiag, ⟨eη⟩, t, B, b₀, hB₀, hBfour, hinner, R, hR, hrest, hgen, hreturns⟩ := hi
  have rationalPower :=
    RationalConstituentGeneratorPowerCompR23.generator_pow_apply_of_four_dvd
      («K» := K) (V := CP) (W := Range (RK) ei) (G := G) (ι := ι × ι)
      (n := pn) (eA := ET) (rho := (RK)) (alpha := alphaT)
      (i := i) (j := j0 i) (D := U) (B := B)
      (tau := τi) (t := t) (R := R)
      (g := CyclicAutomorphismRepresentationR14.generatorElement F.phi)
      (hinner := hinner) (hgen := hgen) hBfour
  letI : Representation.IsIrreducible η.realization.representation := η.realization.irreducible
  refine ⟨⟨i, ?_⟩⟩
  refine ⟨hdiag, eη, t, B, b₀, hB₀, hBfour, hinner, R, hR, hrest, hgen, ?_⟩
  intro Rη jmap cmp q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact CyclicComplexConstituentExtensionR20.extension_irreducible
      F.phi R τi η.realization.representation eη hrest
  · exact CyclicComplexConstituentExtensionR20.extension_inl
      F.phi R τi η.realization.representation eη hrest
  · exact CyclicComplexConstituentExtensionR20.extension_generator_apply
      F.phi R τi η.realization.representation eη
  · exact CyclicComplexConstituentExtensionR20.extension_generator_tmul
      F.phi R τi η.realization.representation eη
  · intro Q hQ m hm x
    have hU := CarterFiniteModelGeneratorConjugacyR18.generatorUnit_map
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W.extension Q hQ
    have hv := congrArg Units.val hU
    change cmp.conjRingEquiv (U.val.baseChange ℂ) = Q.val at hv
    apply CyclicComplexGeneratorPowerR23.extension_generator_pow_apply
      F.phi R τi η.realization.representation eη jmap cmp U.val Q.val hv m ?_ x
    intro v
    exact rationalPower m hm v
  · dsimp only [returnProperty]
    intro γ hfield
    have hγ := hreturns γ hfield
    refine exists_pair_with_suffix hγ ?_
    intro response Sτ hreturn
    intro σ hcompat Sη
    refine ⟨?_, ?_⟩
    · exact CyclicComplexSemilinearReturnR20.conjugateTensor_tmul
        eη.toLinearEquiv γ σ hcompat Sτ
    · exact CyclicComplexSemilinearReturnR20.extension_return
        F.phi R τi η.realization.representation eη γ σ hcompat Sτ
        (fun a => (CyclicLiftQuotientR14.transportedLine F.phi
          (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
          (F.fixes_representatives u)
          (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
          response.nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K))
        hreturn

end Feit.CarterInnerComplexConstituentWitnessR23
