import Feit.E8FiveTensorSquareCommonR54
import Feit.CarterFiniteModelRationalConstituentR19
import Feit.CyclicComplexConstituentExtensionR20
import Feit.RepresentationRangeCarrierR14

/-! Select the actual rational range of the prescribed ordinary constituent
on the SAME original W/Psi/splitting. Its finite dimension, irreducibility,
occurrence, square extension and complex transport are derived. The result
predicate below is constructed internally; it is not a raw source premise.
Actual geometry, Xi, HC occurrence and final full-actor identification remain
separate original inputs or later deductions. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.E8FiveOrdinarySquareRangeR54
open RepresentationIdempotentCornerR2 RationalHeckeCornerR2

section GenericOrdinaryAttachment
universe uCarrier
variable {K A G ι : Type*} {V : Type uCarrier}
  [Field K] [CharZero K] [Algebra K ℂ] [Semiring A] [Algebra ℚ A]
  [Group G] [Finite G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] StandardMatrixProductCornerR2.MatrixProduct (K := ℚ) n)
  (rho0 : Representation K G V)
  (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rho0 rho0)
  (j0 : ∀ i, n i) (phi : MulAut G)
  (Payload : ∀ {Vτ : Type uCarrier} [AddCommGroup Vτ] [Module K Vτ]
    [FiniteDimensional K Vτ], Representation K G Vτ →
      Representation K (CyclicAutomorphismAmbient.Ambient phi) Vτ → Prop)

/-- The ordinary model is the actual primitive rational range, not an
independently supplied carrier. The payload preserves the same correction
operator and upper/lower common returns from the source construction. -/
def OrdinaryRangeSquare (eta : Irr G) : Prop :=
  ∃ i,
    let ei := rationalImage n eA rho0 alpha i (j0 i)
    letI : AddCommGroup (Range rho0 ei) :=
      Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
    letI : Module K (Range rho0 ei) :=
      Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule rho0) _
    letI : FiniteDimensional K (Range rho0 ei) :=
      FiniteDimensional.of_injective (rangeEmbedding rho0 ei) (rangeEmbedding_injective rho0 ei)
    let tau := rangeRepresentation rho0 ei
    ∃ eEta : Representation.Equiv eta.realization.representation
      (IntegralReduction.baseChange (k := ℂ) tau),
    ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient phi) (Range rho0 ei),
      Representation.IsIrreducible R ∧
      (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
      let Reta := CyclicComplexConstituentExtensionR20.extension
        phi R tau eta.realization.representation eEta
      Representation.IsIrreducible Reta ∧
      (∀ g, Reta (SemidirectProduct.inl g) = eta.realization.representation g) ∧
      Payload tau R

private theorem ordinary_range_from_actual_selection (eta : Irr G)
    (hfamily : ∀ {Vτ : Type uCarrier} [AddCommGroup Vτ] [Module K Vτ]
      [FiniteDimensional K Vτ] (tau : Representation K G Vτ)
      [Representation.IsIrreducible tau]
      (f : Representation.IntertwiningMap tau rho0), f ≠ 0 →
        ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient phi) Vτ,
          Representation.IsIrreducible R ∧
          (∀ g, R (SemidirectProduct.inl g) = tau g) ∧ Payload tau R)
    (hselected : ∃ i,
      letI : AddCommGroup (Range rho0 (rationalImage n eA rho0 alpha i (j0 i))) :=
        Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
      Nonempty (Representation.Equiv eta.realization.representation
        (IntegralReduction.baseChange (k := ℂ)
          (rationalRangeRepresentation n eA rho0 alpha i (j0 i))))) :
    OrdinaryRangeSquare n eA rho0 alpha j0 phi Payload eta := by
  letI : Representation.IsIrreducible eta.realization.representation := eta.realization.irreducible
  obtain ⟨i, ⟨eEta⟩⟩ := hselected
  let ei := rationalImage n eA rho0 alpha i (j0 i)
  letI : AddCommGroup (Range rho0 ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
  letI : Module K (Range rho0 ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule rho0) _
  letI : FiniteDimensional K (Range rho0 ei) :=
    FiniteDimensional.of_injective (rangeEmbedding rho0 ei) (rangeEmbedding_injective rho0 ei)
  let tau := rangeRepresentation rho0 ei
  letI : Representation.IsIrreducible tau :=
    rational_range_irreducible n eA rho0 alpha i (j0 i)
  obtain ⟨f, hf⟩ := rational_range_occurs n eA rho0 alpha i (j0 i)
  obtain ⟨R, hR, hrest, hpayload⟩ := hfamily tau f hf
  refine ⟨i, eEta, R, hR, hrest, ?_, ?_, hpayload⟩
  · exact CyclicComplexConstituentExtensionR20.extension_irreducible
      phi R tau eta.realization.representation eEta hrest
  · exact CyclicComplexConstituentExtensionR20.extension_inl
      phi R tau eta.realization.representation eEta hrest

end GenericOrdinaryAttachment


section GenericTensorOrdinaryAttachment
universe uOrdinary
open Representation CoxeterHeckePresentationR2
open RationalHeckeCornerR2 MatrixComponentRangeR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

local instance {K : Type*} [Field K] (sigma : K ≃+* K) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance {K : Type*} [Field K] (sigma : K ≃+* K) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

/- The tensor package is consumed before substituting the original field and
coinduced module. The only extra callback selects the ordinary rational range;
the public caller constructs it from the retained R19 theorem on the same W. -/
private theorem tensor_ordinary_from_actual_selection
    {K G κ VC : Type*} {V : Type uOrdinary}
    [Field K] [CharZero K] [Algebra K ℂ] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup VC] [Module ℂ VC]
    (mat : CoxeterMatrix κ) (param : κ → ℚ) (s : ℚ)
    (rho0 : Representation K G V) (rhoC : Representation ℂ G VC)
    (alphaH : K ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[K]
      IntertwiningMap rho0 rho0)
    (phi : MulAut G) (E : Representation K (Ambient phi) V)
    (Response : (K ≃+* K) → Type*)
    (S : ∀ sigma, Response sigma → V ≃ₛₗ[sigma.toRingHom] V)
    (nu : ∀ sigma, Response sigma → Ambient phi ⧸ normal phi →* Kˣ)
    (Allowed : (K ≃+* K) → Prop)
    (Common : ∀ {Vτ : Type uOrdinary} [AddCommGroup Vτ] [Module K Vτ]
      [FiniteDimensional K Vτ], Representation K (Ambient (phi ^ 2)) Vτ → Prop)
    (hselected : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
      (eA : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
        StandardMatrixProductCornerR2.MatrixProduct (K := ℚ) n)
      (j0 : ∀ i, n i) (eta : Irr G)
      (fEta : IntertwiningMap eta.realization.representation rhoC), fEta ≠ 0 →
      ∃ i,
        letI : AddCommGroup (Range rho0 (rationalImage n eA rho0 alphaH i (j0 i))) :=
          Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
        Nonempty (Representation.Equiv eta.realization.representation
          (IntegralReduction.baseChange (k := ℂ)
            (rationalRangeRepresentation n eA rho0 alphaH i (j0 i)))))
    (hTensor :
    ∃ hs : s ≠ 0,
    ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)),
    (∀ i, param i = s ^ 2) ∧
    let alphaT := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
    let genUnit := Representation.asGroupHom E (generatorElement phi)
    RationalA4TensorActionR19.Holds s hs rho0 alphaT genUnit ∧
    (4 ∣ orderOf phi →
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
        let n := fun i => Fin (d i)
        let pn := fun k : Fin m × Fin m => n k.1 × n k.2
        let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
        let Phi := matrixDecomposition pn ET rho0 alphaT
        ∃ j0 : ∀ k, pn k,
        ∀ {W : Type uOrdinary} [AddCommGroup W] [Module K W]
          (tau : Representation K G W) [IsIrreducible tau]
          [FiniteDimensional K W]
          (f : IntertwiningMap tau rho0), f ≠ 0 →
        ∃ k, ∃ t : Representation.Equiv tau
            (rationalImage pn ET rho0 alphaT k (j0 k)).range.toRepresentation,
          ∃ B : (Matrix (pn k) (pn k) K)ˣ,
            ∃ b : Matrix (pn k) (pn k) ℚ,
              B.val = b.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
              ∃ R : Representation K (Ambient (phi ^ 2)) W,
                IsIrreducible R ∧
                (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
                (∀ x, (t (R (generatorElement (phi ^ 2)) x) : V) =
                  ((genUnit) ^ 2).val (component pn rho0 Phi k B.inv (t x : V))) ∧
                (∀ (sigma : K ≃+* K), Allowed sigma →
                  ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
                    RationalHeckeSemilinearR2.FixesRationalAction
                      rho0 alphaT sigma (S sigma response) ∧
                    (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
                    ∀ a x, U (R a x) =
                      (CyclicSquareAmbientR19.restrictedCharacter phi (nu sigma response)
                        (QuotientGroup.mk' (normal (phi ^ 2)) a) : K) •
                        R a (U x)) ∧ Common R)) :
    ∃ hs : s ≠ 0,
    ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)),
    (∀ i, param i = s ^ 2) ∧
    let alphaT := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
    let genUnit := Representation.asGroupHom E (generatorElement phi)
    RationalA4TensorActionR19.Holds s hs rho0 alphaT genUnit ∧
    (4 ∣ orderOf phi →
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
        let n := fun i => Fin (d i)
        let pn := fun k : Fin m × Fin m => n k.1 × n k.2
        let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
        let Phi := matrixDecomposition pn ET rho0 alphaT
        ∃ j0 : ∀ k, pn k,
        ∀ (eta : Irr G) (fEta : IntertwiningMap eta.realization.representation rhoC),
          fEta ≠ 0 →
          OrdinaryRangeSquare pn (eH.trans ET) rho0 alphaH j0 (phi ^ 2)
            (fun {Vτ} _ _ _ tau R =>
              ∃ k, ∃ t : Representation.Equiv tau
                (rationalImage pn ET rho0 alphaT k (j0 k)).range.toRepresentation,
              ∃ B : (Matrix (pn k) (pn k) K)ˣ,
              ∃ b : Matrix (pn k) (pn k) ℚ,
                B.val = b.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
                (∀ x, (t (R (generatorElement (phi ^ 2)) x) : V) =
                  (genUnit ^ 2).val (component pn rho0 Phi k B.inv (t x : V))) ∧
                (∀ (sigma : K ≃+* K), Allowed sigma →
                  ∃ response : Response sigma, ∃ U : Vτ ≃ₛₗ[sigma.toRingHom] Vτ,
                    RationalHeckeSemilinearR2.FixesRationalAction
                      rho0 alphaT sigma (S sigma response) ∧
                    (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
                    ∀ a x, U (R a x) =
                      (CyclicSquareAmbientR19.restrictedCharacter phi (nu sigma response)
                        (QuotientGroup.mk' (normal (phi ^ 2)) a) : K) •
                        R a (U x)) ∧ Common R) eta) := by
  obtain ⟨hs, eH, hconstant, hact, hSquare⟩ := hTensor
  refine ⟨hs, eH, hconstant, ?_⟩
  intro alphaT genUnit
  refine ⟨hact, ?_⟩
  intro hfour
  obtain ⟨m, d, hd, eA, j0, hfamily⟩ := hSquare hfour
  refine ⟨m, d, hd, eA, ?_⟩
  intro n pn ET Phi
  refine ⟨j0, ?_⟩
  intro eta fEta hfEta
  apply ordinary_range_from_actual_selection
    pn (eH.trans ET) rho0 alphaH j0 (phi ^ 2) _ eta
  · intro Vτ hAdd hMod hfin tau hIr f hf
    obtain ⟨k, t, B, b, hB, hBtwo, R, hR, hrest, hgen, hreturns, hcommon⟩ :=
      hfamily tau f hf
    exact ⟨R, hR, hrest, k, t, B, b, hB, hBtwo, hgen, hreturns, hcommon⟩
  · exact hselected _ pn (eH.trans ET) j0 eta fEta hfEta

end GenericTensorOrdinaryAttachment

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

set_option maxHeartbeats 800000 in
include hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole in
theorem exists_original_ordinary_square_range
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
          let n := fun i => Fin (d₀ i)
          let pn := fun k : Fin m × Fin m => n k.1 × n k.2
          let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
          let Phi := RationalHeckeCornerR2.matrixDecomposition pn ET (RK) alphaT
          ∃ j0 : ∀ k, pn k,
          ∀ (eta : Irr G)
            (fEta : Representation.IntertwiningMap eta.realization.representation
              (Representation.coind (Subgroup.subtype (C.parabolic b J))
                (MonoidHom.comp rho
                  (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))),
            fEta ≠ 0 →
            OrdinaryRangeSquare pn (eH.trans ET) (RK) alphaH j0 (F.phi ^ 2)
              (fun {Vτ} _ _ _ τ R =>
              ∃ k, ∃ t : Representation.Equiv τ
              (RationalHeckeCornerR2.rationalImage pn ET (RK) alphaT k (j0 k)).range.toRepresentation,
            ∃ B : (Matrix (pn k) (pn k) K)ˣ,
              ∃ b₀ : Matrix (pn k) (pn k) ℚ,
                B.val = b₀.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
                  (∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement (F.phi ^ 2)) x)).val : CP) =
                    (U ^ 2).val (MatrixComponentRangeR14.component pn (RK) Phi k B.inv ((t x).val : CP))) ∧
                  (∀ (γ : K ≃+* K)
                    (hfield : ∀ x : K, (x : ℂ) ∈ characterField rho.character → γ x = x),
                    ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
                      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
                      r horder hweyl E γ,
                    ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom Vτ Vτ,
                      RationalHeckeSemilinearR2.FixesRationalAction (RK) alphaT γ response.AC ∧
                      (∀ x, ((t (Sτ x)).val : CP) = response.AC ((t x).val : CP)) ∧
                      ∀ a x, Sτ (R a x) =
                        (CyclicSquareAmbientR19.restrictedCharacter F.phi (line response.nu)
                          (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal (F.phi ^ 2)) a) : K) •
                            R a (Sτ x)) ∧
                  letI : Algebra K cyclotomicClosure :=
                    (IntermediateField.inclusion
                      (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
                  ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
                    FixesFieldInCyclotomicClosure (characterField rho.character) sigma →
                    Nonempty (CyclotomicCommonReturn (CyclicAutomorphismAmbient.normal (F.phi ^ 2))
                      ((CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)).comap
                        (CyclicSquareAmbientR19.inclusion F.phi))
                      (RepresentationHomBaseChangeR2.coordinates
                        (IntegralReduction.baseChange (k := cyclotomicClosure) R))
                      (RepresentationHomBaseChangeR2.coordinates
                        (IntegralReduction.baseChange (k := cyclotomicClosure)
                          ((FM).representation.comp ((CyclicSquareAmbientR19.inclusion F.phi).subgroupComap
                            (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))))) sigma)) eta) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hreal := E8FiveTensorSquareCommonR54.exists_original_tensor_square_common
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole
    hBasis hAbsolute r horder hweyl hsquare
  obtain ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, hTensor⟩ := hreal
  refine ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, ?_⟩
  intro E U alphaH line ell hleft hright hcross htau htauLeft s hanchor
  refine tensor_ordinary_from_actual_selection
    (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin) param s (RK) _ alphaH F.phi E
    (fun gamma => CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl E gamma)
    (fun _ response => response.AC)
    (fun _ response => line response.nu)
    (fun gamma => ∀ x : K, (x : ℂ) ∈ characterField rho.character → gamma x = x)
    (fun {Vτ} _ _ _ R =>
      letI : Algebra K cyclotomicClosure :=
        (IntermediateField.inclusion
          (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
      ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure (characterField rho.character) sigma →
        Nonempty (CyclotomicCommonReturn (CyclicAutomorphismAmbient.normal (F.phi ^ 2))
          ((CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)).comap
            (CyclicSquareAmbientR19.inclusion F.phi))
          (RepresentationHomBaseChangeR2.coordinates
            (IntegralReduction.baseChange (k := cyclotomicClosure) R))
          (RepresentationHomBaseChangeR2.coordinates
            (IntegralReduction.baseChange (k := cyclotomicClosure)
              ((FM).representation.comp ((CyclicSquareAmbientR19.inclusion F.phi).subgroupComap
                (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))))) sigma))
    ?_ ?_
  · intro idx hidx hDec n hIndexFinite hdn eA j0 eta fEta hfEta
    have hselected := CarterFiniteModelRationalConstituentR19.existsUnique_rational_constituent
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W.extension n
      (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
      param eA Ψ j0 eta fEta hfEta
    obtain ⟨i, hi, _⟩ := hselected
    exact ⟨i, hi.1⟩
  · exact hTensor ell hleft hright hcross htau htauLeft s hanchor

end Feit.E8FiveOrdinarySquareRangeR54
