import Feit.CarterComplexConstituentWitnessR21
import Feit.CyclicComplexCharacterReturnR20
import Feit.FiniteCyclotomicComplexRestrictionR20

/-! The original complex automorphism is restricted to the SAME finite
cyclotomic field. The same chosen extension and response give its literal
character return. No extension of an arbitrary coefficient automorphism is
assumed, and no model, index or constituent is chosen a second time. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterComplexConstituentCharacterR21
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

def Property (i : ι × ι) : Prop :=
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
  ∃ eη : Representation.Equiv η.realization.representation
    (IntegralReduction.baseChange (k := ℂ) τi),
  ∃ t : Representation.Equiv τi
      (rationalImage pn ET (RK) alphaT i (j0 i)).range.toRepresentation,
  ∃ B : (Matrix (pn i) (pn i) K)ˣ,
    ∃ b₀ : Matrix (pn i) (pn i) ℚ,
      B.val = b₀.map (algebraMap ℚ K) ∧ B ^ 4 = 1 ∧
      ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient F.phi)
          (Range (RK) ei),
        Representation.IsIrreducible R ∧
        (∀ g, R (SemidirectProduct.inl g) = τi g) ∧
        (∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x)).val : CP) =
          U.val (MatrixComponentRangeR14.component pn (RK) Phi i B.inv ((t x).val : CP))) ∧
        let Rη := CyclicComplexConstituentExtensionR20.extension
          F.phi R τi η.realization.representation eη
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
        ∀ (σ₀ : ℂ ≃+* ℂ)
          (hσ₀ : ∀ z : ℂ, z ∈ characterField rho.character → σ₀ z = z),
          let γ := FiniteCyclotomicComplexRestrictionR20.restriction (FM) σ₀
          ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
            C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
            r horder hweyl E γ,
          ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom
              (Range (RK) ei) (Range (RK) ei),
            RationalHeckeSemilinearR2.FixesRationalAction (RK) alphaT γ response.AC ∧
            (∀ x, ((t (Sτ x)).val : CP) = response.AC ((t x).val : CP)) ∧
            (∀ a x, Sτ (R a x) =
              (line response.nu
                (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
                  R a (Sτ x)) ∧
            (∀ (σ : ℂ ≃+* ℂ)
              (hcompat : ∀ c : K, σ (algebraMap K ℂ c) = algebraMap K ℂ (γ c)),
              let Sη := CyclicComplexSemilinearReturnR20.conjugateTensor
                eη.toLinearEquiv γ σ hcompat Sτ
              (∀ (c : ℂ) (v : Range (RK) ei),
                Sη (eη.symm (c ⊗ₜ[K] v)) = eη.symm (σ c ⊗ₜ[K] Sτ v)) ∧
              ∀ a x, Sη (Rη a x) =
                algebraMap K ℂ (line response.nu
                  (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
                    Rη a (Sη x)) ∧
            ∀ a, σ₀ (Rη.character a) =
              algebraMap K ℂ (line response.nu
                (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) *
                  Rη.character a

/-- Character return for the same selected extension, with coefficient
compatibility derived by restricting each original complex automorphism. -/
structure Witness where
  index : ι × ι
  property : Property C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W n mat param Psi s eH eA j0 η index

private theorem exists_pair_with_character {A : Sort*} {B : A → Sort*}
    {P Q R S T : ∀ a, B a → Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b ∧ S a b)
    (ht : ∀ a b, R a b → T a b) :
    ∃ a b, P a b ∧ Q a b ∧ R a b ∧ S a b ∧ T a b := by
  obtain ⟨a, b, hP, hQ, hR, hS⟩ := h
  exact ⟨a, b, hP, hQ, hR, hS, ht a b hR⟩

theorem nonempty_witness
    (hw : Nonempty (CarterComplexConstituentWitnessR21.Witness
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
  have hi := w.property
  obtain ⟨hdiag, eη, t, B, b₀, hB₀, hBfour, R, hR, hrest, hgen,
    hRη, hrestη, hgenη, htmulη, hreturns⟩ := hi
  refine ⟨⟨i, ?_⟩⟩
  refine ⟨hdiag, eη, t, B, b₀, hB₀, hBfour, R, hR, hrest, hgen, ?_⟩
  intro Rη
  refine ⟨hRη, hrestη, hgenη, htmulη, ?_⟩
  intro σ₀ hσ₀ γ
  have hfield := FiniteCyclotomicComplexRestrictionR20.fixes_subfield
    (FM) σ₀ (characterField rho.character) hσ₀
  have hcompat := FiniteCyclotomicComplexRestrictionR20.compatible (FM) σ₀
  have hγ := hreturns γ hfield
  refine exists_pair_with_character hγ ?_
  intro response Sτ hreturn a
  exact CyclicComplexCharacterReturnR20.extension_character_return
    F.phi R τi η.realization.representation eη γ σ₀ hcompat Sτ
    (fun a => (CyclicLiftQuotientR14.transportedLine F.phi
      (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
      (F.fixes_representatives u)
      (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
      response.nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K))
    hreturn a

end Feit.CarterComplexConstituentCharacterR21
