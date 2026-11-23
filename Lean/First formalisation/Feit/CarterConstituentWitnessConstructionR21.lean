import Feit.CarterConstituentWitnessR21
import Feit.CarterFiniteModelDiagonalConstituentR20
import Feit.CarterFiniteModelGeneratorConjugacyR18
import Feit.RationalTensorDecompositionTransportR20
import Feit.RepresentationRangeCarrierR14

/-! On one supplied original model and rational splitting, construct the named
constituent witness from the actual all-constituent extension family. The complex
constituent selects the rational index; the extension family's internal index is
proved equal by inequivalence of distinct rational primitive ranges. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterConstituentWitnessConstructionR21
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

open CarterConstituentWitnessR21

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

universe uG

variable {G : Type uG} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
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
local notation "CPC" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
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

theorem nonempty_constituent_witness
    (hs : s ≠ 0)
    (hact :
      letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
        (F.levi_map J) (hn)
      RationalA4TensorActionR19.Holds s hs (RK)
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans
          (HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi))
        (CarterFiniteModelGeneratorConjugacyR18.generatorUnit
          C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
          r horder hweyl W.extension))
    (hfamily : ExtensionFamily.{uG, _, _, _, _, _, _, _, uG}
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0)
    (f : Representation.IntertwiningMap η.realization.representation (RC))
    (hf : f ≠ 0) (hη : ∀ g : G, η (F.phi g) = η g)
    (Q : (Module.End ℂ CPC)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C (hBN)
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext W.extension.z)
    (hcov : ∀ g : G, Q.val * (RC) g * Q.inv = (RC) (F.phi g)) :
    Nonempty (ConstituentWitness C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W n mat param Psi s eH eA j0 η) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hselect := CarterFiniteModelDiagonalConstituentR20.exists_diagonal_constituent
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W.extension n mat param Psi s hs eH eA hact j0 η f hf hη Q hQ hcov
  obtain ⟨i, hdiag, hηrange⟩ := hselect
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
  have hselected := selected_range_payload pn eH ET (RK) alphaH j0 i
    (fun k => k.1 = k.2)
    (fun hirr fK hfK => by
      letI : Representation.IsIrreducible τi := hirr
      exact hfamily τi fK hfK) hdiag
  exact ⟨⟨i, hdiag, hηrange, hselected⟩⟩

end Feit.CarterConstituentWitnessConstructionR21
