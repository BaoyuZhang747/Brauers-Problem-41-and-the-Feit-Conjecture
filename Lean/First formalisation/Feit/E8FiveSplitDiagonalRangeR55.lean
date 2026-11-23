import Feit.CarterOriginalA4TensorDataR20
import Feit.CarterFiniteModelRationalReturnR18
import Feit.RationalA4SplitResponseExtensionsR19
import Feit.CarterFiniteModelDiagonalConstituentR20
import Feit.CarterOriginalCyclicExtensionR16
import Feit.CyclicComplexConstituentExtensionR20
import Feit.RepresentationRangeCarrierR14

/-! One original W/T/Psi supplies the split twisted tensor action and all
coefficient responses. For a prescribed phi-fixed ordinary eta, the retained
diagonal theorem selects its actual rational range. Inequivalence of distinct
ranges identifies the extension consumer's index with this very index.
The rational fourth-period correction, extension and complex transport are
constructed before responses. No independent existential W is identified,
and no pure-flip second-period identity replaces the split fourth-period law.
Original root/HC applicability, lower Xi, full actor and family population
remain separate from this same-model original composition. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.E8FiveSplitDiagonalRangeR55
open Representation CoxeterHeckePresentationR2
open RationalHeckeCornerR2 MatrixComponentRangeR14 RepresentationIdempotentCornerR2
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

local instance {K : Type*} [Field K] (sigma : K ≃+* K) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance {K : Type*} [Field K] (sigma : K ≃+* K) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

universe uV

section AbstractRange
variable {K G : Type*} {V : Type uV} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Finite G] [AddCommGroup V] [Module K V]
  (s : ℚ) (m : ℕ) (d : Fin m → ℕ)
  (eA : TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
    ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ)
  (rho0 : Representation K G V)
  (alpha : K ⊗[ℚ] (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)) ≃ₐ[K]
    IntertwiningMap rho0 rho0)
  (phi : MulAut G) (E : Representation K (Ambient phi) V)
  (j0 : ∀ i : Fin m × Fin m, Fin (d i.1) × Fin (d i.2))
  (Response : (K ≃+* K) → Type*)
  (S : ∀ sigma, Response sigma → V ≃ₛₗ[sigma.toRingHom] V)
  (nu : ∀ sigma, Response sigma → Ambient phi ⧸ normal phi →* Kˣ)
  (Allowed : (K ≃+* K) → Prop)

/-- Output predicate on the literal diagonal range and the prescribed eta.
It is produced by the public original factory below, never a raw premise. -/
def DiagonalRangeExtension (eta : Irr G) : Prop :=
  let n := fun i => Fin (d i)
  let pn := fun i : Fin m × Fin m => n i.1 × n i.2
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
  let Phi := matrixDecomposition pn ET rho0 alpha
  let gen := Representation.asGroupHom E (generatorElement phi)
  ∃ i : Fin m × Fin m,
    let ei := rationalImage pn ET rho0 alpha i (j0 i)
    letI : AddCommGroup (Range rho0 ei) :=
      Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
    letI : Module K (Range rho0 ei) :=
      Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule rho0) _
    let tau := rangeRepresentation rho0 ei
    i.1 = i.2 ∧
    ∃ eEta : Representation.Equiv eta.realization.representation
      (IntegralReduction.baseChange (k := ℂ) tau),
    ∃ t : Representation.Equiv tau ei.range.toRepresentation,
    ∃ B : (Matrix (pn i) (pn i) K)ˣ,
    ∃ b : Matrix (pn i) (pn i) ℚ,
      B.val = b.map (algebraMap ℚ K) ∧ B ^ 4 = 1 ∧
      ∃ R : Representation K (Ambient phi) (Range rho0 ei),
        IsIrreducible R ∧ (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
        let Reta := CyclicComplexConstituentExtensionR20.extension
          phi R tau eta.realization.representation eEta
        IsIrreducible Reta ∧
        (∀ g, Reta (SemidirectProduct.inl g) = eta.realization.representation g) ∧
        (∀ x, (t (R (generatorElement phi) x) : V) =
          gen.val (component pn rho0 Phi i B.inv (t x : V))) ∧
        ∀ sigma, Allowed sigma →
          ∃ response : Response sigma, ∃ U : (Range rho0 ei) ≃ₛₗ[sigma.toRingHom] (Range rho0 ei),
            RationalHeckeSemilinearR2.FixesRationalAction rho0 alpha sigma (S sigma response) ∧
            (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
            ∀ a x, U (R a x) =
              (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • R a (U x)

private theorem attach_actual_diagonal_range (eta : Irr G)
    (hselected : ∃ i : Fin m × Fin m,
      let n := fun i => Fin (d i)
      let pn := fun i : Fin m × Fin m => n i.1 × n i.2
      let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
      let ei := rationalImage pn ET rho0 alpha i (j0 i)
      letI : AddCommGroup (Range rho0 ei) :=
        Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
      letI : Module K (Range rho0 ei) :=
        Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule rho0) _
      i.1 = i.2 ∧ Nonempty (Representation.Equiv eta.realization.representation
        (IntegralReduction.baseChange (k := ℂ) (rangeRepresentation rho0 ei))))
    (hfamily :
      let n := fun i => Fin (d i)
      let pn := fun i : Fin m × Fin m => n i.1 × n i.2
      let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
      let Phi := matrixDecomposition pn ET rho0 alpha
      let gen := Representation.asGroupHom E (generatorElement phi)
      ∀ {W : Type uV} [AddCommGroup W] [Module K W]
        (tau : Representation K G W) [IsIrreducible tau]
        (f : IntertwiningMap tau rho0), f ≠ 0 →
      ∃ j, ∃ t : Representation.Equiv tau
          (rationalImage pn ET rho0 alpha j (j0 j)).range.toRepresentation,
        j.1 = j.2 →
        ∃ B : (Matrix (pn j) (pn j) K)ˣ,
        ∃ b : Matrix (pn j) (pn j) ℚ,
          B.val = b.map (algebraMap ℚ K) ∧ B ^ 4 = 1 ∧
          ∃ R : Representation K (Ambient phi) W,
            IsIrreducible R ∧ (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
            (∀ x, (t (R (generatorElement phi) x) : V) =
              gen.val (component pn rho0 Phi j B.inv (t x : V))) ∧
            ∀ sigma, Allowed sigma →
              ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
                RationalHeckeSemilinearR2.FixesRationalAction rho0 alpha sigma (S sigma response) ∧
                (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
                ∀ a x, U (R a x) =
                  (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • R a (U x)) :
    DiagonalRangeExtension s m d eA rho0 alpha phi E j0 Response S nu Allowed eta := by
  let n := fun i => Fin (d i)
  let pn := fun i : Fin m × Fin m => n i.1 × n i.2
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
  obtain ⟨i, hdiag, ⟨eEta⟩⟩ := hselected
  let ei := rationalImage pn ET rho0 alpha i (j0 i)
  letI : AddCommGroup (Range rho0 ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
  letI : Module K (Range rho0 ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule rho0) _
  let tau := rangeRepresentation rho0 ei
  letI : IsIrreducible tau := rational_range_irreducible pn ET rho0 alpha i (j0 i)
  letI : IsIrreducible eta.realization.representation := eta.realization.irreducible
  obtain ⟨f, hf⟩ := rational_range_occurs pn ET rho0 alpha i (j0 i)
  obtain ⟨j, t, hresult⟩ := hfamily tau f hf
  have hji : j = i := by
    by_contra hne
    exact distinct_rational_ranges_not_equivalent pn ET rho0 alpha j0 i j (Ne.symm hne)
      ⟨t.trans (RepresentationRangeCarrierR14.rangeRepresentationEquiv rho0
        (rationalImage pn ET rho0 alpha j (j0 j))).symm⟩
  subst j
  obtain ⟨B, b, hB, hBfour, R, hR, hrest, hgen, hreturn⟩ := hresult hdiag
  refine ⟨i, hdiag, eEta, t, B, b, hB, hBfour, R, hR, hrest, ?_, ?_, hgen, hreturn⟩
  · exact CyclicComplexConstituentExtensionR20.extension_irreducible
      phi R tau eta.realization.representation eEta hrest
  · exact CyclicComplexConstituentExtensionR20.extension_inl
      phi R tau eta.realization.representation eEta hrest
end AbstractRange

section AbstractTensor
private theorem split_diagonal_from_tensor
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
    {K G VC κ : Type*} {V : Type uV} [Field K] [CharZero K] [Algebra K ℂ] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module ℂ VC]
    (mat : CoxeterMatrix κ) (param : κ → ℚ) (s : ℚ)
    (rho0 : Representation K G V) (rhoC : Representation ℂ G VC)
    (alphaH : K ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[K]
      IntertwiningMap rho0 rho0)
    (phi : MulAut G) (E : Representation K (Ambient phi) V)
    (hrest : ∀ g, E (SemidirectProduct.inl g) = rho0 g)
    (Response : (K ≃+* K) → Type*)
    (S : ∀ sigma, Response sigma → V ≃ₛₗ[sigma.toRingHom] V)
    (nu : ∀ sigma, Response sigma → Ambient phi ⧸ normal phi →* Kˣ)
    (Allowed : (K ≃+* K) → Prop)
    (hresponse : ∀ sigma, Allowed sigma →
      ∃ response, RationalHeckeSemilinearR2.FixesRationalAction rho0 alphaH sigma (S sigma response))
    (hreturnE : ∀ sigma response a x, S sigma response (E a x) =
      (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • E a (S sigma response x))
    (hselected : ∀ (hs : s ≠ 0)
      (eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
        (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2))),
      let alphaT := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs rho0 alphaT
        (Representation.asGroupHom E (generatorElement phi)) →
      ∀ (m : ℕ) (d : Fin m → ℕ)
      (eA : TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ] ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ)
      (j0 : ∀ i : Fin m × Fin m, Fin (d i.1) × Fin (d i.2))
      (eta : Irr G) (f : IntertwiningMap eta.realization.representation rhoC),
      f ≠ 0 → (∀ g, eta (phi g) = eta g) →
      ∃ i : Fin m × Fin m,
        let n := fun i => Fin (d i)
        let pn := fun i : Fin m × Fin m => n i.1 × n i.2
        let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
        let ei := rationalImage pn ET rho0 alphaT i (j0 i)
        letI : AddCommGroup (Range rho0 ei) :=
          Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
        letI : Module K (Range rho0 ei) :=
          Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule rho0) _
        i.1 = i.2 ∧ Nonempty (Representation.Equiv eta.realization.representation
          (IntegralReduction.baseChange (k := ℂ) (rangeRepresentation rho0 ei))))
    (hTensor : ∃ hs : s ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
        (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      let alphaT := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs rho0 alphaT
        (Representation.asGroupHom E (generatorElement phi))) :
    ∃ hs : s ≠ 0,
    ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)),
    (∀ i, param i = s ^ 2) ∧
    let alphaT := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
    RationalA4TensorActionR19.Holds s hs rho0 alphaT
      (Representation.asGroupHom E (generatorElement phi)) ∧
    (4 ∣ orderOf phi →
      ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ] ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
      ∃ j0 : ∀ i : Fin m × Fin m, Fin (d i.1) × Fin (d i.2),
      ∀ (eta : Irr G) (f : IntertwiningMap eta.realization.representation rhoC),
        f ≠ 0 → (∀ g, eta (phi g) = eta g) →
        DiagonalRangeExtension s m d eA rho0 alphaT phi E j0 Response S nu Allowed eta) := by
  obtain ⟨hs, eH, hconstant, hact⟩ := hTensor
  refine ⟨hs, eH, hconstant, ?_⟩
  intro alphaT
  refine ⟨hact, ?_⟩
  intro hfour
  have hresponses : ∀ sigma, Allowed sigma →
      ∃ response, RationalHeckeSemilinearR2.FixesRationalAction rho0 alphaT sigma (S sigma response) := by
    intro sigma hAllowed
    exact Exists.imp (fun response h a x => h (eH.symm a) x) (hresponse sigma hAllowed)
  obtain ⟨m, d, hd, eA, j0, hfamily⟩ :=
    RationalA4SplitResponseExtensionsR19.exists_split_diagonal_extensions
      hBasis hAbsolute s hs rho0 alphaT phi E hrest
      Response S nu Allowed hresponses hreturnE hact hfour
  refine ⟨m, d, hd, eA, j0, ?_⟩
  intro eta f hf hEta
  exact attach_actual_diagonal_range s m d eA rho0 alphaT phi E j0 Response S nu Allowed eta
    (hselected hs eH hact m d eA j0 eta f hf hEta) hfamily
end AbstractTensor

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


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})


include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
private theorem with_original_corrected_unit
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ))
    (Target : Prop)
    (consume : ∀ Q : (Module.End ℂ
        (standardInducedSpace C (standardGeometry C (hg)) J hJ rho))ˣ,
      Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
        (hroot hstruct) (hg) F J hJ u hu rho Xi hext z →
      (∀ g, Q.val * CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho g * Q.inv =
        CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho (F.phi g)) → Target) :
    Target := by
  have hunit := CarterOriginalCyclicExtensionR16.exists_corrected_unit
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hpositive r horder hweyl z hz
  obtain ⟨Q, hQ, _, hcov⟩ := hunit
  exact consume Q hQ hcov

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive in
private theorem original_diagonal_range_selection
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (W :
      letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
        (F.levi_map J) (hn)
      CarterExtremeFamilyReturnR18.FamilyReturn
        C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
    {L : Type*} (mat : CoxeterMatrix L) (param : L → ℚ)
    (Psi : CoxeterHeckePresentationR2.Algebra K mat (fun i => (param i : K)) ≃ₐ[K]
      Representation.IntertwiningMap (RK) (RK))
    (s : ℚ) (hs : s ≠ 0)
    (eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
       CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)))
    (m : ℕ) (d₀ : Fin m → ℕ)
    (eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
      ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ)
    (hact :
      letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
        (F.levi_map J) (hn)
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT
        (Representation.asGroupHom W.extension.E
          (CyclicAutomorphismRepresentationR14.generatorElement F.phi)))
    (j0 : ∀ i : Fin m × Fin m, Fin (d₀ i.1) × Fin (d₀ i.2))
    (eta : Irr G)
    (fEta : Representation.IntertwiningMap eta.realization.representation
      (Representation.coind (Subgroup.subtype (C.parabolic b J))
        (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))))
    (hfEta : fEta ≠ 0) (hEta : ∀ g, eta (F.phi g) = eta g) :
    ∃ i : Fin m × Fin m,
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      let n := fun i => Fin (d₀ i)
      let pn := fun i : Fin m × Fin m => n i.1 × n i.2
      let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
      let ei := rationalImage pn ET (RK) alphaT i (j0 i)
      letI : AddCommGroup (Range (RK) ei) :=
        Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
      letI : Module K (Range (RK) ei) :=
        Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
      i.1 = i.2 ∧ Nonempty (Representation.Equiv eta.realization.representation
        (IntegralReduction.baseChange (k := ℂ) (rangeRepresentation (RK) ei))) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  refine with_original_corrected_unit
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hpositive
    r horder hweyl W.extension.z W.extension.z_square _ ?_
  intro Q hQ hcov
  exact CarterFiniteModelDiagonalConstituentR20.exists_diagonal_constituent
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W.extension (fun i => Fin (d₀ i))
    mat param Psi s hs eH eA hact j0 eta fEta hfEta hEta Q hQ hcov

include hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole in
set_option maxHeartbeats 800000 in
theorem exists_original_split_diagonal_range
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
      ∃ tau : Equiv.Perm ↥T,
        (∀ i : T, ∃ c : ℚ, 0 < c ∧
          relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
            c • (tau i : X ⧸ C.rootSpan J)) ∧
        (∀ i j, M (tau i) (tau j) = M i j) ∧
        (∀ i, param (tau i) = param i) ∧
      let E := W.extension.E
      let U := Representation.asGroupHom E
        (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ
      let line := CyclicLiftQuotientR14.transportedLine F.phi
        (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
        (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
      ∀ (ell : (Fin 4 ⊕ Fin 4) ≃ ↥T),
        (∀ i j : Fin 4,
          M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j) →
        (∀ i j : Fin 4,
          M (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j) →
        (∀ i j : Fin 4, M (ell (Sum.inl i)) (ell (Sum.inr j)) = 2) →
        (∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i)) →
        (∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev)) →
      ∀ (s : ℚ), param (ell (Sum.inl 0)) = s ^ 2 →
      ∃ hs : s ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT U ∧
      (4 ∣ orderOf F.phi →
      ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
      ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
        ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
      ∃ j0 : ∀ i : Fin m × Fin m, Fin (d₀ i.1) × Fin (d₀ i.2),
      ∀ (eta : Irr G)
        (fEta : Representation.IntertwiningMap eta.realization.representation
          (Representation.coind (Subgroup.subtype (C.parabolic b J))
            (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))),
        fEta ≠ 0 → (∀ g, eta (F.phi g) = eta g) →
        DiagonalRangeExtension s m d₀ eA (RK) alphaT F.phi E j0
          (fun gamma => CarterFiniteModelReturnWitnessR17.CoefficientResponse
            C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
            r horder hweyl E gamma)
          (fun _ response => response.AC)
          (fun _ response => line response.nu)
          (fun gamma => ∀ x : K, (x : ℂ) ∈ characterField rho.character → gamma x = x) eta) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hreal := CarterOriginalA4TensorDataR20.exists_original_pair_tensor_action
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole r horder hweyl hsquare
  obtain ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, hTensor⟩ := hreal
  refine ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, ?_⟩
  intro E U alphaH line ell hleft hright hcross htau htauLeft s hanchor
  refine split_diagonal_from_tensor hBasis hAbsolute
    (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
    param s (RK) _ alphaH F.phi E W.extension.restriction
    (fun gamma => CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl E gamma)
    (fun _ response => response.AC) (fun _ response => line response.nu)
    (fun gamma => ∀ x : K, (x : ℂ) ∈ characterField rho.character → gamma x = x)
    ?_ (fun gamma response => response.ambient_return) ?_ ?_
  · intro gamma hfield
    exact Exists.imp (fun response h => h.2)
      (CarterFiniteModelRationalReturnR18.exists_rational_response
        C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl W
        (fun i : T => ⟨i.val, hTall i i.property, hrays i i.property⟩)
        (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
        param Ψ hΨ gamma hfield)
  · intro hs eH alphaT hact m d₀ eA j0 eta fEta hfEta hEta
    exact original_diagonal_range_selection
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu rho hirr hcusp Xi hext hB hpositive
      r horder hweyl W
      (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
      param Ψ s hs eH m d₀ eA hact j0 eta fEta hfEta hEta
  · exact hTensor ell hleft hright hcross htau htauLeft s hanchor

end Feit.E8FiveSplitDiagonalRangeR55
