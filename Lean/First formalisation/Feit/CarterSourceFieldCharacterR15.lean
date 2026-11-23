import Feit.CarterMovingFieldRepresentationR15
import Feit.CyclicLiftInflatedSourceR14

/-! The SAME chosen extension on the actual cyclic lift fixes the character
of the field-transformed moving representation. All inverse maps act on the
original Levi and its original coordinate carrier; no character equality is
assumed. -/
noncomputable section
namespace Feit.CarterSourceFieldCharacterR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingLeviEquivR15 CarterMovingRankOneR15
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (action action_lift lowerHom sourceUnit)
open CyclicLiftInflatedSourceR14 (lowerAction source_lower_covariance)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (u : D.W)
  (hu : C.imageSimple u J = J)

include hBN hroot hu in
theorem representative_normalizes :
    C.representative u ∈ Subgroup.normalizer (C.levi J : Set G) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change C.conjugate (C.representative u) (C.levi J) = C.levi J
  rw [CarterMovingRootGroupsR15.levi_conjugate C hBN hroot, hu]

local notation "hn" => representative_normalizes C hBN hroot J u hu
local notation "a" => lowerAction F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)

theorem lowerAction_apply (l : C.levi J) :
    (a) l = leviEquiv C hBN hroot u J J hu (F.phiLevi J l) := by
  apply Subtype.ext
  change action F.phi (lift F.phi (C.representative u)) (l : G) =
    C.representative u * F.phi (l : G) * (C.representative u)⁻¹
  rw [action_lift]
  rfl

theorem inverse_pullback (l : C.levi J) :
    (leviEquiv C hBN hroot u J J hu).symm ((F.phiLevi J).symm l) = (a).symm l := by
  rw [← CarterMovingFieldRepresentationR15.phiLevi_moving_symm C hBN hroot F u J J hu]
  apply (a).injective
  rw [MulEquiv.apply_symm_apply, lowerAction_apply C hBN hroot F J u hu,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

variable {d : ℕ} (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Ξ : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (lowerHom F.phi (C.levi J) (C.representative u) l) = ρ l)

include hext in
theorem field_moved_character (l : C.levi J) :
    (F.fieldRho J (movedRho C hBN hroot u J J hu ρ)).character l = ρ.character l := by
  change ρ.character ((leviEquiv C hBN hroot u J J hu).symm
    ((F.phiLevi J).symm l)) = ρ.character l
  rw [inverse_pullback C hBN hroot F J u hu]
  let A := sourceUnit F.phi (C.levi J) (C.representative u) Ξ
  have hc : A * ρ.asGroupHom ((a).symm l) = ρ.asGroupHom l * A := by
    apply Units.ext
    change A.val * ρ ((a).symm l) = ρ l * A.val
    simpa only [MulEquiv.apply_symm_apply] using
      source_lower_covariance F.phi (C.levi J) (C.representative u)
        (F.levi_map J) (hn) Ξ ρ hext ((a).symm l)
  have he : ρ.asGroupHom l = A * ρ.asGroupHom ((a).symm l) * A⁻¹ := by
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
  have hv := congrArg Units.val he
  change ρ l = A.val * ρ ((a).symm l) * (A⁻¹).val at hv
  change LinearMap.trace ℂ (Fin d → ℂ) (ρ ((a).symm l)) =
    LinearMap.trace ℂ (Fin d → ℂ) (ρ l)
  rw [hv, LinearMap.trace_conj]

end Feit.CarterSourceFieldCharacterR15
