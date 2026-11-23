import Feit.CarterFiniteModelRationalConstituentR19
import Feit.RationalTensorDecompositionTransportR20

/-! A supplied original model and its corrected covariance select the SAME
rational primitive range of an actual field-invariant ordinary constituent.
The tensor action derives its diagonal index. The corrected unit is explicit
intermediate data; the original existential caller constructs it internally. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelDiagonalConstituentR20
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13 StandardMatrixProductCornerR2
open RepresentationIdempotentCornerR2 RationalHeckeCornerR2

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
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))).Normal]
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (ext : CarterFiniteModelReturnWitnessR17.ExtensionWitness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "Mdl" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CPK" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "CPC" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))


local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl ext
variable {κ ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (mat : CoxeterMatrix κ) (param : κ → ℚ)
  (Psi : CoxeterHeckePresentationR2.Algebra
    (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat (fun i => algebraMap ℚ (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) (param i)) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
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

local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := Kc) (M := G → Fin d → Kc)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))


theorem exists_diagonal_constituent
    (s : ℚ) (hs : s ≠ 0)
    (eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
        CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)))
    (eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
      MatrixProduct (K := ℚ) n)
    (hact : RationalA4TensorActionR19.Holds s hs (RK)
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : Kc ≃ₐ[Kc] Kc) eH.symm).trans
        (HeckeRationalActionRecognitionR18.rationalEquiv Kc mat param (RK) Psi)) (U))
    (j₀ : ∀ i : ι × ι, n i.1 × n i.2) (η : Irr G)
    (f : Representation.IntertwiningMap η.realization.representation (RC))
    (hf : f ≠ 0) (hη : ∀ g : G, η (F.phi g) = η g)
    (Q : (Module.End ℂ CPC)ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext ext.z)
    (hcov : ∀ g : G, Q.val * (RC) g * Q.inv = (RC) (F.phi g)) :
    ∃ i : ι × ι,
      let ei := rationalImage (fun i : ι × ι => n i.1 × n i.2)
        (eH.trans (SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA)) (RK)
        (HeckeRationalActionRecognitionR18.rationalEquiv Kc mat param (RK) Psi) i (j₀ i)
      letI : AddCommGroup (Range (RK) ei) :=
        Submodule.addCommGroup (R := MonoidAlgebra Kc G) (M := Representation.asModule (RK)) _
      letI : Module Kc (Range (RK) ei) :=
        Submodule.module' (R := MonoidAlgebra Kc G) (S := Kc) (M := Representation.asModule (RK)) _
      i.1 = i.2 ∧ Nonempty (Representation.Equiv η.realization.representation
        (IntegralReduction.baseChange (k := ℂ) (rangeRepresentation (RK) ei))) := by
  have hselect := CarterFiniteModelRationalConstituentR19.existsUnique_rational_constituent
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl ext (fun i : ι × ι => n i.1 × n i.2) mat param
    (eH.trans (SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA)) Psi j₀ η f hf
  obtain ⟨i, hi, _⟩ := hselect
  have hfixed := hi.2.2 F.phi Q hQ hη hcov
  have hdiag : i.1 = i.2 :=
    RationalTensorDecompositionTransportR20.diagonal_of_original_component_fixed
      n (RK) (HeckeRationalActionRecognitionR18.rationalEquiv Kc mat param (RK) Psi)
      s hs eH eA (U) hact i.1 i.2 (j₀ i).1 (j₀ i).2 hfixed
  refine ⟨i, ?_⟩
  let ei := rationalImage (fun i : ι × ι => n i.1 × n i.2)
    (eH.trans (SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA)) (RK)
    (HeckeRationalActionRecognitionR18.rationalEquiv Kc mat param (RK) Psi) i (j₀ i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra Kc G) (M := Representation.asModule (RK)) _
  letI : Module Kc (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra Kc G) (S := Kc) (M := Representation.asModule (RK)) _
  exact ⟨hdiag, hi.1⟩

end Feit.CarterFiniteModelDiagonalConstituentR20
