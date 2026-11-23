import Feit.CarterOriginalSplitA4ConstituentExtensionsR19
import Feit.CarterFiniteModelRationalConstituentR19
import Feit.RationalTensorDecompositionTransportR20
import Feit.CarterOriginalCyclicExtensionR16
import Feit.RepresentationRangeCarrierR14
import Feit.CarterFiniteModelDiagonalConstituentR20

/-! One original coefficient model and one rational decomposition serve every
actual field-invariant ordinary constituent. The same rational primitive range
is identified after scalar extension. Its diagonal index is derived from
character inertia, and the internally selected extension index is proved equal
by inequivalence of distinct ranges. All return maps retain the original model.
The type identification, tensor action and divisibility hypotheses remain
explicit; no diagonal or selected-index equality is supplied. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterOriginalRationalConstituentExtensionsR20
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

private theorem selected_index_eq
    {K A B G V ι : Type*} [Field K] [CharZero K]
    [Semiring A] [Algebra ℚ A] [Semiring B] [Algebra ℚ B]
    [Group G] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (e : A ≃ₐ[ℚ] B)
    (eB : B ≃ₐ[ℚ] StandardMatrixProductCornerR2.MatrixProduct (K := ℚ) n)
    (rho : Representation K G V)
    (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rho rho)
    (j0 : ∀ i, n i) (i k : ι)
    (t : Representation.Equiv
      (rationalRangeRepresentation n (e.trans eB) rho alpha i (j0 i))
      (rationalImage n eB rho
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans alpha)
        k (j0 k)).range.toRepresentation) : k = i := by
  have t' : Representation.Equiv
      (rationalRangeRepresentation n (e.trans eB) rho alpha i (j0 i))
      (rationalImage n (e.trans eB) rho alpha k (j0 k)).range.toRepresentation := by
    have he := congrArg
      (fun z : Representation.IntertwiningMap rho rho =>
        Representation.Equiv
          (rationalRangeRepresentation n (e.trans eB) rho alpha i (j0 i))
          z.range.toRepresentation)
      (RationalTensorDecompositionTransportR20.rationalImage_trans
        n e eB rho alpha k (j0 k)).symm
    exact Eq.mp he t
  by_contra hki
  exact distinct_rational_ranges_not_equivalent
    n (e.trans eB) rho alpha j0 i k (Ne.symm hki)
      ⟨t'.trans (RepresentationRangeCarrierR14.rangeRepresentationEquiv
        rho (rationalImage n (e.trans eB) rho alpha k (j0 k))).symm⟩

private theorem selected_range_payload
    {K A B G V ι : Type*} [Field K] [CharZero K]
    [Semiring A] [Algebra ℚ A] [Semiring B] [Algebra ℚ B]
    [Group G] [Finite G] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (e : A ≃ₐ[ℚ] B)
    (eB : B ≃ₐ[ℚ] StandardMatrixProductCornerR2.MatrixProduct (K := ℚ) n)
    (rho : Representation K G V)
    (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rho rho)
    (j0 : ∀ i, n i) (i : ι) (Allowed : ι → Prop)
    {Payload : ∀ k : ι, Representation.Equiv
      (rationalRangeRepresentation n (e.trans eB) rho alpha i (j0 i))
      (rationalImage n eB rho
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans alpha)
        k (j0 k)).range.toRepresentation → Prop}
    (hfamily :
      Representation.IsIrreducible
        (rationalRangeRepresentation n (e.trans eB) rho alpha i (j0 i)) →
      ∀ f : Representation.IntertwiningMap
        (rationalRangeRepresentation n (e.trans eB) rho alpha i (j0 i)) rho,
        f ≠ 0 → ∃ k, ∃ t, Allowed k → Payload k t)
    (hi : Allowed i) :
    ∃ t, Payload i t := by
  have hirr := rational_range_irreducible n (e.trans eB) rho alpha i (j0 i)
  obtain ⟨f, hf⟩ := rational_range_occurs n (e.trans eB) rho alpha i (j0 i)
  obtain ⟨k, t, hresult⟩ := hfamily hirr f hf
  have hki : k = i := selected_index_eq n e eB rho alpha j0 i k t
  subst k
  exact ⟨t, hresult hi⟩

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
local notation "CPC" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))

local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})

include hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole in
theorem exists_original_rational_constituent_extensions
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
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ
      let line := CyclicLiftQuotientR14.transportedLine F.phi
        (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
        (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
      ∀ (s : ℚ) (hs : s ≠ 0)
        (eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2))),
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT U →
      4 ∣ orderOf F.phi →
      ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
        ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
            ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
          let n := fun i => Fin (d₀ i)
          let pn := fun k : Fin m × Fin m => n k.1 × n k.2
          let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
          let Phi := RationalHeckeCornerR2.matrixDecomposition pn ET (RK) alphaT
          ∃ j0 : ∀ k, pn k,
          ∀ (η : Irr G)
            (f : Representation.IntertwiningMap η.realization.representation (RC)),
            f ≠ 0 → (∀ g : G, η (F.phi g) = η g) →
          ∃ i : Fin m × Fin m,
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
                            R a (Sτ x) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hfamily := CarterOriginalSplitA4ConstituentExtensionsR19.exists_original_split_diagonal_extensions
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole
    hBasis hAbsolute r horder hweyl hsquare
  obtain ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ, hfamily⟩ := hfamily
  refine ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ, ?_⟩
  intro E U alphaH line s hs eH alphaT hact hfour
  obtain ⟨m, d₀, hd₀, eA, hfamily⟩ := hfamily s hs eH hact hfour
  refine ⟨m, d₀, hd₀, eA, ?_⟩
  intro n pn ET Phi
  letI : ∀ i, NeZero (d₀ i) := hd₀
  obtain ⟨j0, hfamily⟩ := hfamily
  refine ⟨j0, ?_⟩
  intro η f hf hη
  have hunit := CarterOriginalCyclicExtensionR16.exists_corrected_unit
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hpositive
    r horder hweyl W.extension.z W.extension.z_square
  obtain ⟨Q, hQ, _, hcov⟩ := hunit
  have hselect := CarterFiniteModelDiagonalConstituentR20.exists_diagonal_constituent
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W.extension n
    (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
    param Ψ s hs eH eA hact j0 η f hf hη Q hQ hcov
  obtain ⟨i, hdiag, hηrange⟩ := hselect
  let ei := rationalImage pn (eH.trans ET) (RK) alphaH i (j0 i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : Module K (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
  let τi := rangeRepresentation (RK) ei
  have hselected := selected_range_payload pn eH ET (RK) alphaH j0 i
    (fun k => k.1 = k.2)
    (fun hirr fK hfK => by
      letI : Representation.IsIrreducible τi := hirr
      exact hfamily τi fK hfK) hdiag
  exact ⟨i, hdiag, hηrange, hselected⟩

end Feit.CarterOriginalRationalConstituentExtensionsR20
