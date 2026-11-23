import Feit.CarterOriginalCoefficientRealizationR18
import Feit.CarterFiniteModelA4ConstituentExtensionsR19

/-! The original hypotheses construct one return family and its coefficient
realization. Every original constituent then uses that same family and
realization in the selected diagonal extension theorem. Rational splitting,
the diagonal tensor identification, original generator action and order
divisibility remain explicit. No separate realization is supplied. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterOriginalA4ConstituentExtensionsR19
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

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

  (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)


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
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


variable {A I₀ : Type} [Ring A] [Algebra ℚ A]
  [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
  (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
  (rA : ℚ) (hrA : rA ≠ 0)
  (rhoA : CoxeterHeckePresentationR2.TypeA ℚ 5 (rA ^ 2) →ₐ[ℚ] A)
  (hrhoA : Function.Surjective rhoA) (e : A ≃ₐ[ℚ] Matrix I₀ I₀ ℚ)

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole in
theorem exists_original_diagonal_extensions
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    ∃ W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl,
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho,
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)),
    ∃ hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q,
    let rayIndex : T → Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
    let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin
    ∃ param : T → ℚ,
    ∃ Ψ : CoxeterHeckePresentationR2.Algebra K M (fun i => (param i : K)) ≃ₐ[K]
        Representation.IntertwiningMap (RK) (RK),
      (∀ i : T, 1 < param i) ∧
      (∀ i : T, (Ψ (CoxeterHeckePresentationR2.generator K M
        (fun j => (param j : K)) i)).toLinearMap =
          (W.normalizations.data (rayIndex i)).2.2.2) ∧
      let E := W.extension.E
      let U := Representation.asGroupHom E
        (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
      let alpha := HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ
      let line := CyclicLiftQuotientR14.transportedLine F.phi
        (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
        (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
      ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (n : κ → Type*)
        [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
        (eA : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (∀ k, Matrix (n k) (n k) ℚ))
        (j0 : ∀ k, n k)
        {Vτ : Type*} [AddCommGroup Vτ] [Module K Vτ]
        (τ : Representation K G Vτ) [Representation.IsIrreducible τ]
        (f : Representation.IntertwiningMap τ (RK)), f ≠ 0 →
    ∃ k, ∃ t : Representation.Equiv τ
        (RationalHeckeCornerR2.rationalImage n eA (RK) alpha k (j0 k)).range.toRepresentation,
      ∀ (eTensor : A ⊗[ℚ] A ≃ₐ[ℚ] Matrix (n k) (n k) ℚ),
      let B : (Matrix (n k) (n k) K)ˣ := TypeA4SelectedComponentCorrectionR19.matrixUnit
        hBasis hAbsolute rA hrA rhoA hrhoA e eTensor
      (∀ x y : A,
        U.val.comp
          ((MatrixComponentRangeR14.component n (RK)
            (RationalHeckeCornerR2.matrixDecomposition n eA (RK) alpha) k
            (TypeA4SelectedComponentCorrectionR19.rationalEmbedding eTensor
              (x ⊗ₜ[ℚ] y))).toLinearMap.comp U.inv) =
        (MatrixComponentRangeR14.component n (RK)
          (RationalHeckeCornerR2.matrixDecomposition n eA (RK) alpha) k
          (TypeA4SelectedComponentCorrectionR19.rationalEmbedding eTensor
            (y ⊗ₜ[ℚ]
              ((TypeA4SplitTensorCorrectionR14.unit hBasis hAbsolute rA hrA rhoA hrhoA e).val *
                x * ((TypeA4SplitTensorCorrectionR14.unit
                  hBasis hAbsolute rA hrA rhoA hrhoA e)⁻¹).val)))).toLinearMap) →
      4 ∣ orderOf F.phi →
      ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) Vτ,
        Representation.IsIrreducible R ∧
        (∀ g, R (SemidirectProduct.inl g) = τ g) ∧
        (∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x)).val : CP) =
          U.val (MatrixComponentRangeR14.component n (RK)
            (RationalHeckeCornerR2.matrixDecomposition n eA (RK) alpha) k B.inv ((t x).val : CP))) ∧
        ∀ (γ : K ≃+* K)
          (hfield : ∀ x : K, (x : ℂ) ∈ characterField rho.character → γ x = x),
          ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
            C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
            r horder hweyl E γ,
          ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom Vτ Vτ,
            RationalHeckeSemilinearR2.FixesRationalAction (RK) alpha γ response.AC ∧
            (∀ x, ((t (Sτ x)).val : CP) = response.AC ((t x).val : CP)) ∧
            ∀ a x, Sτ (R a x) =
              (line response.nu
                (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
                R a (Sτ x) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hreal := CarterOriginalCoefficientRealizationR18.exists_original_coefficient_realization
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole r horder hweyl hsquare
  dsimp only at hreal
  obtain ⟨W, T, hTall, hlin, hrays, cs, hcs, hT, hspan, hcone, hgroup, hadapt,
    A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hp,
    Phi, hPhi, hPhiAction, Ψ, hparam, hΨ, hSquare⟩ := hreal
  refine ⟨W, T, hTall, hlin, hrays, param, Ψ,
    (fun i => (hA i).2.2.1), hΨ, ?_⟩
  intro E U alpha line
  intro κ hκ dκ n hnF hnD eA j0 Vτ hV hmod τ hτ f hf
  exact CarterFiniteModelA4ConstituentExtensionsR19.selected_diagonal
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W
    (fun i : T => ⟨i.val, hTall i i.property, hrays i i.property⟩)
    (matrix C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho T hTall hlin)
    param Ψ hΨ hBasis hAbsolute rA hrA rhoA hrhoA e n eA j0 τ f hf

end Feit.CarterOriginalA4ConstituentExtensionsR19
