import Feit.CarterOriginalAmbientInductionR25
import Feit.HeckeCommutantAmbientRangeR25

/-! The actual ambient induction equivalence restricts to the original normal
representation and transports its literal character-projector ranges.
No component choice or full-commutant centrality is used. -/
noncomputable section
namespace Feit.CarterOriginalInducedProjectorR26
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicAutomorphismAmbient
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftQuotientR14 (carrier)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (standardInflated C hgeo J hJ rho)
local notation "XiP" => CarterOriginalAmbientCoinductionR25.sourceInflation C hgeo F J hJ Xi
local notation "HP" => carrier F.phi (C.parabolic b J) 1
local notation "Induced" => Representation.ind (Subgroup.subtype (HP)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced)
  (SemidirectProduct.inl : G →* Ambient F.phi)
local notation "Eambient" => CarterOriginalFieldOperatorR25.extension C hgeo F J hJ rho Xi hext
local notation "j" => CarterOriginalAmbientInductionR25.inductionEquiv C hgeo F J hJ rho Xi hext

/-- Restriction of the prescribed ambient induction equivalence to the normal group. -/
def normalEquiv : Representation.Equiv (NormalInduced) R :=
  Representation.Equiv.mk (j).toLinearEquiv (fun g => by
    apply LinearMap.ext
    intro x
    have h := IntertwiningMap.isIntertwining (Induced) (Eambient)
      (j).toIntertwiningMap (SemidirectProduct.inl g) x
    rw [CarterOriginalFieldOperatorR25.extension_inl] at h
    exact h)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  (tau : Representation ℂ G U)

/-- The actual induction map intertwines the two literal character projectors. -/
theorem projector_intertwines :
    (IsotypicCharacterProjectorR2.operator tau R).comp (j).toLinearMap =
      (j).toLinearMap.comp (IsotypicCharacterProjectorR2.operator tau (NormalInduced)) :=
  IsotypicCharacterProjectorR2.operator_natural tau (NormalInduced) R
    (normalEquiv C hgeo F J hJ rho Xi hext).toIntertwiningMap

/-- Both directions use preimages under the same induction equivalence. -/
theorem projector_range_map :
    (LinearMap.range (IsotypicCharacterProjectorR2.operator tau (NormalInduced))).map
      (j).toLinearMap = LinearMap.range (IsotypicCharacterProjectorR2.operator tau R) := by
  have hn := projector_intertwines C hgeo F J hJ rho Xi hext tau
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨(j) z, LinearMap.congr_fun hn z⟩
  · rintro ⟨y, rfl⟩
    refine ⟨IsotypicCharacterProjectorR2.operator tau (NormalInduced) ((j).symm y),
      ⟨(j).symm y, rfl⟩, ?_⟩
    have h := LinearMap.congr_fun hn ((j).symm y)
    change IsotypicCharacterProjectorR2.operator tau R ((j) ((j).symm y)) =
      (j) (IsotypicCharacterProjectorR2.operator tau (NormalInduced) ((j).symm y)) at h
    rw [Representation.Equiv.apply_symm_apply] at h
    exact h.symm

/-- The induced and original projector ranges are equivalent through the prescribed map. -/
def projectorRangeEquiv :
    LinearMap.range (IsotypicCharacterProjectorR2.operator tau (NormalInduced)) ≃ₗ[ℂ]
      LinearMap.range (IsotypicCharacterProjectorR2.operator tau R) :=
  (j).toLinearEquiv.ofSubmodules _ _ (projector_range_map C hgeo F J hJ rho Xi hext tau)

theorem projectorRangeEquiv_value
    (x : LinearMap.range (IsotypicCharacterProjectorR2.operator tau (NormalInduced))) :
    (projectorRangeEquiv C hgeo F J hJ rho Xi hext tau x).val = (j) x.val := rfl

end Feit.CarterOriginalInducedProjectorR26
