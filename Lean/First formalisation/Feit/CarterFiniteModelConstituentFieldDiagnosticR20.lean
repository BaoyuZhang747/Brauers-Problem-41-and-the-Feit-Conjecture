import Mathlib.Tactic.Trace
import Feit.RationalRangeCharacterFieldR20
import Feit.CarterFiniteModelRationalReturnR18
import Feit.CarterFiniteModelRationalConstituentR19

/-! SAME-model constituent field containment from the original coefficient
response and the actual rational primitive range. No inertia or extension
field conclusion, diagonal condition, or new splitting choice is asserted. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelConstituentFieldDiagnosticR20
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
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp ρ (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J ρ

variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]


local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (ρK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

theorem source_field_le : characterField ρ.character ≤ (FM).field := by
  apply characterField_le_iff.mpr
  intro l
  rw [← CyclicLiftFiniteCyclotomicModelR16.lower_character
    F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB l]
  exact ((ρK).character l).property

/-- Every original constituent has value field contained in the source value
field. The chosen rational range and all responses belong to the supplied W. -/
theorem constituent_field_le
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB r horder hweyl)
    {κ : Type*} (rayIndex : κ → Ray) (mat : CoxeterMatrix κ) (param : κ → ℚ)
    (Psi : CoxeterHeckePresentationR2.Algebra K mat
      (fun i => algebraMap ℚ K (param i)) ≃ₐ[K] Representation.IntertwiningMap (RK) (RK))
    (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator K mat
      (fun j => algebraMap ℚ K (param j)) i)).toLinearMap =
        (W.normalizations.data (rayIndex i)).2.2.2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (∀ i, Matrix (n i) (n i) ℚ))
    (j0 : ∀ i, n i) (eta : Irr G)
    (f : Representation.IntertwiningMap eta.realization.representation (RC))
    (hf : f ≠ 0) : eta.field ≤ characterField ρ.character := by
  trace "FIELD_STAGE_1_PROOF_ENTERED"
  have hselected := CarterFiniteModelRationalConstituentR19.existsUnique_rational_constituent
    C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
    r horder hweyl W.extension n mat param eA Psi j0 eta f hf
  obtain ⟨i, hi, _⟩ := hselected
  let alpha := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let a := RationalMatrixBaseChangeR2.rationalIdempotent n eA i (j0 i)
  letI : AddCommGroup (RepresentationIdempotentCornerR2.Range (RK)
      (RationalHeckeCornerR2.rationalImage n eA (RK) alpha i (j0 i))) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  obtain ⟨ei⟩ := hi.1
  trace "FIELD_STAGE_2_SELECTED_EQUIVALENCE"
  letI hVFinite : FiniteDimensional K CP := by
    dsimp only [CarterOriginalCoefficientPeriodR16.space]
    infer_instance
  trace "FIELD_STAGE_3_BEFORE_GENERIC_FIELD"
  apply @RationalRangeCharacterFieldR20.constituent_field_le
    (FM).field (characterField ρ.character)
    (FiniteCyclotomicRealisation.field_finiteDimensional (FM))
    (FiniteCyclotomicRealisation.field_isGalois (FM))
    (source_field_le C F J u ρ hirr Ξ hext hB)
    (CoxeterHeckePresentationR2.Algebra ℚ mat param) G CP _ _ _ _ _ hVFinite
    (RK) alpha a eta ei
  trace "FIELD_STAGE_4_GENERIC_FIELD_APPLIED"
  intro gamma hfield
  trace "FIELD_STAGE_5_BEFORE_ORIGINAL_RESPONSE"
  obtain ⟨response, _, hfix⟩ := CarterFiniteModelRationalReturnR18.exists_rational_response
    C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
    r horder hweyl W rayIndex mat param Psi hPsi gamma hfield
  trace "FIELD_STAGE_6_ORIGINAL_RESPONSE_SELECTED"
  refine ⟨response.AC, hfix, ?_⟩
  intro g x
  have hx := response.ambient_return (SemidirectProduct.inl g) x
  have hq : QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi)
      (SemidirectProduct.inl g) = 1 := by
    apply (CyclicAutomorphismAmbient.quotientEquiv F.phi).injective
    rw [map_one, CyclicAutomorphismAmbient.quotientEquiv_mk]
    rfl
  have hx0 : response.AC (W.extension.E (SemidirectProduct.inl g) x) =
      W.extension.E (SemidirectProduct.inl g) (response.AC x) := by
    simpa only [hq, map_one, Units.val_one, one_smul] using hx
  exact (congrArg (fun A : Module.End K CP => response.AC (A x))
    (W.extension.restriction g)).symm.trans
      (hx0.trans (congrArg (fun A : Module.End K CP => A (response.AC x))
        (W.extension.restriction g)))

end Feit.CarterFiniteModelConstituentFieldDiagnosticR20
