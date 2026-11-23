import Feit.CarterCyclotomicCommonReturnR22
import Feit.E8FiveOriginalSquareCommonReturnR51

/-! The SAME actual coefficient response supplies the lower square return.
The upper return is an internal result of E8FiveOriginalSquareSourceR54,
not a cited background premise. The coefficient automorphism is the actual
restriction of the given cyclotomic automorphism fixing the source field.
No diagonal index or new lower representation/line is chosen. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8FiveOriginalSquareResponseR54
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)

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

local instance originalFiniteDimensional : FiniteDimensional K CP := by
  dsimp only [CarterOriginalCoefficientPeriodR16.space]
  infer_instance

local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ



theorem original_square_common_from_response
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) CP)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : FixesFieldInCyclotomicClosure (characterField rho.character) sigma) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    letI : Algebra K cyclotomicClosure :=
      (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
    let hsource := CarterFiniteModelConstituentFieldR20.source_field_le
      C F J u rho hirr Xi hext hB
    let gamma := CyclotomicConstituentRestrictionR21.restrictFixing
      (characterField rho.character) K hsource
      (FiniteCyclotomicRealisation.field_le_closure (FM)) sigma hfix
    let line := CyclicLiftQuotientR14.transportedLine (Z := Kˣ) F.phi
      (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
      (F.fixes_representatives u)
      (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
    ∀ (response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
        C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl E gamma)
      {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (R : Representation K (CyclicAutomorphismAmbient.Ambient (F.phi ^ 2)) V)
      (T : V ≃ₛₗ[gamma.toRingHom] V),
      (∀ a x, T (R a x) =
        (CyclicSquareAmbientR19.restrictedCharacter F.phi (line response.nu)
          (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal (F.phi ^ 2)) a) : K) •
            R a (T x)) →
      ∃ Q : CyclotomicCommonReturn (CyclicAutomorphismAmbient.normal (F.phi ^ 2))
          ((CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)).comap
            (CyclicSquareAmbientR19.inclusion F.phi))
          (RepresentationHomBaseChangeR2.coordinates
            (IntegralReduction.baseChange (k := cyclotomicClosure) R))
          (RepresentationHomBaseChangeR2.coordinates
            (IntegralReduction.baseChange (k := cyclotomicClosure)
              ((FM).representation.comp ((CyclicSquareAmbientR19.inclusion F.phi).subgroupComap
                (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))))) sigma,
        Q.returnCharacter = CyclotomicSemilinearCommonReturnR22.mappedLine
          (CyclicAutomorphismAmbient.normal (F.phi ^ 2))
          (CyclicSquareAmbientR19.restrictedCharacter F.phi (line response.nu)) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  letI : Algebra K cyclotomicClosure :=
    (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
  intro hsource gamma line response V hV hmod hfin R T hT
  have hcompat := CyclotomicConstituentRestrictionR21.restrictFixing_compatible
    (characterField rho.character) K hsource
    (FiniteCyclotomicRealisation.field_le_closure (FM)) sigma hfix
  have hlower : ∀ h x, response.A ((FM).representation h x) =
      (line response.nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi)
        (h : CyclicAutomorphismAmbient.Ambient F.phi)) : K) •
          (FM).representation h (response.A x) := by
    intro h x
    have hline := CyclicLiftQuotientR14.transportedLine_mk (Z := Kˣ)
      F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn) r horder (F.fixes_representatives u)
      (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) response.nu h
    have hv := congrArg (fun z : Kˣ => (z : K) •
      (FM).representation h (response.A x)) hline
    exact (response.source_return h x).trans hv.symm
  exact E8FiveOriginalSquareCommonReturnR51.original_square_common_return
    F.phi (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
    (FM).representation gamma response.A (line response.nu) R sigma hcompat T hT hlower

end Feit.E8FiveOriginalSquareResponseR54
