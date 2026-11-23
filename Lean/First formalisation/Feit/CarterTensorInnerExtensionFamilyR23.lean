import Feit.CarterTensorExtensionFamilyR21
import Feit.CarterInnerConstituentWitnessR23
import Feit.RationalA4InnerResponseExtensionsR23

/-! One actual tensor witness on a supplied original return family determines
one rational matrix decomposition and basepoint family before all constituents.
The same W, realization, extension and coefficient responses are used throughout.
This retains innerness in the new ExtensionFamily; no second model or
rational splitting is supplied. The constituent carrier universe is the same
as G, matching the actual fixed-model constituent constructor. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterTensorInnerExtensionFamilyR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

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
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "FM" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho

variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]

variable (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W : CarterExtremeFamilyReturnR18.FamilyReturn
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  {L : Type*}
  (rayIndex : L → CarterOriginalExtremeFamilyR18.EligibleRay
    C hstruct hroot hlevi J rho)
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

local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
  r horder hweyl W.extension

theorem exists_extension_family
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
    (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator K mat
      (fun j => (param j : K)) i)).toLinearMap =
        (W.normalizations.data (rayIndex i)).2.2.2)
    (tensor : RationalA4TensorWitnessR21.Witness K mat param (RK) Psi s (U))
    (hfour : 4 ∣ orderOf F.phi) :
    ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
      ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
        ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
      ∃ j0 : ∀ i : Fin m × Fin m, Fin (d₀ i.1) × Fin (d₀ i.2),
        CarterInnerConstituentWitnessR23.ExtensionFamily.{uG, _, _, _, _, _, _, _, uG}
          C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
          r horder hweyl W (fun i => Fin (d₀ i)) mat param Psi s
          tensor.decomposition eA j0 := by
  let alphaT := RationalA4TensorWitnessR21.tensorRealization
    K mat param (RK) Psi s tensor.decomposition
  let hn := CarterSourceFieldCharacterR15.representative_normalizes
    C hstruct.2.2.2.2.1 (hroot hstruct) J u hu
  let line := CyclicLiftQuotientR14.transportedLine (Z := Kˣ) F.phi
    (C.levi J) (C.representative u) (F.levi_map J) hn r horder
    (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
  have hfamily := RationalA4InnerResponseExtensionsR23.exists_split_diagonal_extensions_with_innerness
    hBasis hAbsolute s tensor.nonzero (RK) alphaT F.phi W.extension.E
    W.extension.restriction
    (Response := fun γ => CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W.extension.E γ)
    (S := fun γ response => response.AC)
    (nu := fun γ response => line response.nu)
    (Allowed := fun γ => ∀ x : K, (x : ℂ) ∈ characterField rho.character → γ x = x)
    (fun γ hfield => by
      have hresponse := CarterFiniteModelRationalReturnR18.exists_rational_response
        C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl W rayIndex mat param Psi hPsi γ hfield
      exact Exists.imp (fun response h a x => h.2 (tensor.decomposition.symm a) x)
        hresponse)
    (fun γ response => response.ambient_return) tensor.action hfour
  obtain ⟨m, d₀, hd, eA, j0, hfamily⟩ := hfamily
  exact ⟨m, d₀, hd, eA, j0, hfamily⟩

end Feit.CarterTensorInnerExtensionFamilyR23
