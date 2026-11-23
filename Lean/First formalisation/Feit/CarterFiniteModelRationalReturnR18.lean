import Feit.CarterExtremeFamilyReturnR18
import Feit.HeckeRationalActionRecognitionR18

/-! The SAME original family-return record supplies one coefficient response
fixing the rational Hecke action of a specified realization. Its normalization
family, extension, quotient character and semilinear maps are retained. The
realization and generator law are the intermediate outputs of the original
coefficient-field assembly. One response is obtained from the given record. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelRationalReturnR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible ρ)
  (Ξ : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "FM" => model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (ρK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (ρK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J ρ

variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]

theorem exists_rational_response
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB r horder hweyl)
    {ι : Type*} (rayIndex : ι → Ray) (M : CoxeterMatrix ι) (param : ι → ℚ)
    (Ψ : CoxeterHeckePresentationR2.Algebra K M
      (fun i => algebraMap ℚ K (param i)) ≃ₐ[K] Representation.IntertwiningMap (RK) (RK))
    (hΨ : ∀ i, (Ψ (CoxeterHeckePresentationR2.generator K M
      (fun j => algebraMap ℚ K (param j)) i)).toLinearMap =
        (W.normalizations.data (rayIndex i)).2.2.2)
    (γ : K ≃+* K)
    (hfield : ∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x) :
    ∃ R : CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
      r horder hweyl W.extension.E γ,
      (∀ (q : Ray) (f : CP),
        R.AC ((W.normalizations.data q).2.2.2 f) =
          (W.normalizations.data q).2.2.2 (R.AC f)) ∧
      RationalHeckeSemilinearR2.FixesRationalAction (RK)
        (HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ) γ R.AC := by
  have hresponse := W.response γ hfield
  obtain ⟨R, hfixed⟩ := hresponse
  refine ⟨R, hfixed, ?_⟩
  exact HeckeRationalActionRecognitionR18.fixes_rationalAction
    K M param (RK) Ψ (fun i => (W.normalizations.data (rayIndex i)).2.2.2)
    hΨ γ R.AC (fun i f => hfixed (rayIndex i) f)

end Feit.CarterFiniteModelRationalReturnR18
