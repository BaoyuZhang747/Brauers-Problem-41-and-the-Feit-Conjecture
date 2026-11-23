import Feit.ComponentSourceCondition
import Feit.CentralQuotientMatchedPair
import Feit.E6CyclicCentreCoverActorR45
import Feit.UniversalCentralQuotientLiteralR12
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! The final Type A central-quotient paragraph, applied to the same original
matched realization. Cyclicity of the actual centre makes the selected
central kernel characteristic, so its image in the actual ambient group is
normal. The retained central-quotient constructor then supplies all four
matched clauses. This needs only the induced actor, not a universal cover
or a claim that every quotient automorphism lifts. -/
noncomputable section
set_option Elab.async false
namespace Feit.TypeAOriginalCentralQuotientR48
open CyclotomicQuotientData MatchedQuotientGroups CentralQuotientMatchedPair

variable {T : Type} [Group T] [Group.IsPerfect T]
  [IsCyclic (Subgroup.center T)]
  (rho : OrdinaryIrreducibleCharacter T)
  (P : CyclotomicMatchedPairRealization T rho rho.automorphismStabilizer)
  (W : Subgroup T) (hW : W ≤ Subgroup.center T ⊓ rho.representation.ker)

include hW in
theorem sourceKernelNormal : W.Normal :=
  UniversalCentralQuotientLiteralR12.centralNormal W (hW.trans inf_le_left)

include hW in
theorem sourceKernelCharacteristic : W.Characteristic := by
  letI := sourceKernelNormal rho W hW
  have h := E6CyclicCentreCoverActorR45.central_kernel_characteristic
    (QuotientGroup.mk' W) (by simpa only [QuotientGroup.ker_mk'] using hW.trans inf_le_left)
  simpa only [QuotientGroup.ker_mk'] using h

abbrev normalKernel : Subgroup P.normal := W.comap P.normalEquiv.toMonoidHom
abbrev ambientKernel : Subgroup P.ambient := (normalKernel rho P W).map P.normal.subtype

include hW in
theorem normalKernelCharacteristic : (normalKernel rho P W).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro a n hn
  have hh := Subgroup.characteristic_iff_le_comap.mp
    (sourceKernelCharacteristic rho W hW) (MulAut.congr P.normalEquiv a) hn
  change P.normalEquiv (a n) ∈ W
  change P.normalEquiv (a (P.normalEquiv.symm (P.normalEquiv n))) ∈ W at hh
  simpa only [P.normalEquiv.symm_apply_apply] using hh

include hW in
theorem ambientKernelNormal : (ambientKernel rho P W).Normal := by
  letI := normalKernelCharacteristic rho P W hW
  exact ConjAct.normal_of_characteristic_of_normal

include hW in
theorem ambientKernel_le_centralKernel :
    ambientKernel rho P W ≤ centralKernel (rho.pullbackOfEquiv P.normalEquiv) := by
  rintro x ⟨n, hn, rfl⟩
  refine ⟨n, ⟨?_, ?_⟩, rfl⟩
  · apply Subgroup.mem_center_iff.mpr
    intro m
    apply P.normalEquiv.injective
    simpa only [map_mul, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe] using
      Subgroup.mem_center_iff.mp (hW hn).1 (P.normalEquiv m)
  · exact (hW hn).2

local instance originalNormalPerfect : Group.IsPerfect P.normal :=
  Group.IsPerfect.ofSurjective (f := P.normalEquiv.symm.toMonoidHom) P.normalEquiv.symm.surjective

/-- The literal quotient of the original ambient matched pair. -/
def quotientPair :
    letI := ambientKernelNormal rho P W hW
    CyclotomicMatchedPairData
    (normalImage (N := P.normal) (ambientKernel rho P W))
    (lowerImage (H := P.lower) (ambientKernel rho P W))
    (descendedTheta P.pair (ambientKernel rho P W) (ambientKernel_le_centralKernel rho P W hW))
    (conjugationImage (normalImage (N := P.normal) (ambientKernel rho P W))) := by
  letI := ambientKernelNormal rho P W hW
  exact pair P.pair (ambientKernel rho P W) (ambientKernel_le_centralKernel rho P W hW)

/-- The original abstract group maps onto exactly the normal image. -/
def originalProjection :
    letI := ambientKernelNormal rho P W hW
    T →* normalImage (N := P.normal) (ambientKernel rho P W) := by
  letI := ambientKernelNormal rho P W hW
  exact (imageMap (quotientMap (ambientKernel rho P W)) P.normal).comp P.normalEquiv.symm.toMonoidHom

theorem originalProjection_surjective :
    Function.Surjective (originalProjection rho P W hW) := by
  letI := ambientKernelNormal rho P W hW
  exact (imageMap_surjective _ _).comp P.normalEquiv.symm.surjective

include hW in
theorem originalProjection_kernel :
    letI := ambientKernelNormal rho P W hW
    (originalProjection rho P W hW).ker = W := by
  letI := ambientKernelNormal rho P W hW
  ext t
  change imageMap (quotientMap (ambientKernel rho P W)) P.normal (P.normalEquiv.symm t) = 1 ↔ t ∈ W
  rw [Subtype.ext_iff]
  change ((P.normalEquiv.symm t : P.ambient) : P.ambient ⧸ ambientKernel rho P W) = 1 ↔ t ∈ W
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨n, hn, he⟩
    have hn' : n = P.normalEquiv.symm t := Subtype.ext he
    change P.normalEquiv n ∈ W at hn
    simpa only [hn', P.normalEquiv.apply_symm_apply] using hn
  · intro ht
    refine ⟨P.normalEquiv.symm t, ?_, rfl⟩
    change P.normalEquiv (P.normalEquiv.symm t) ∈ W
    simpa only [P.normalEquiv.apply_symm_apply] using ht

/-- Thus the actual normal image is the literal prescribed quotient T/W. -/
def quotientEquiv :
    letI := sourceKernelNormal rho W hW
    letI := ambientKernelNormal rho P W hW
    T ⧸ W ≃* normalImage (N := P.normal) (ambientKernel rho P W) := by
  letI := sourceKernelNormal rho W hW
  letI := ambientKernelNormal rho P W hW
  exact (QuotientGroup.quotientMulEquivOfEq (originalProjection_kernel rho P W hW).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (originalProjection rho P W hW)
      (originalProjection_surjective rho P W hW))

theorem original_character (t : T) :
    letI := ambientKernelNormal rho P W hW
    (descendedTheta P.pair (ambientKernel rho P W)
      (ambientKernel_le_centralKernel rho P W hW)).character
        (originalProjection rho P W hW t) = rho.character t := by
  letI := ambientKernelNormal rho P W hW
  change (theta P.pair (ambientKernel rho P W) _).character
    (imageMap (quotientMap (ambientKernel rho P W)) P.normal (P.normalEquiv.symm t)) = _
  rw [theta_character_image]
  change rho.character (P.normalEquiv (P.normalEquiv.symm t)) = _
  rw [P.normalEquiv.apply_symm_apply]

/-- The quotient actor is exactly the action induced by the original ambient
representative; P.action has the full original character stabilizer as range. -/
theorem quotient_action_projection (omega : P.ambient) (t : T) :
    letI := ambientKernelNormal rho P W hW
    ((quotientPair rho P W hW).action (quotientMap (ambientKernel rho P W) omega) :
      MulAut (normalImage (N := P.normal) (ambientKernel rho P W)))
        (originalProjection rho P W hW t) =
      originalProjection rho P W hW (P.action omega t) := by
  letI := ambientKernelNormal rho P W hW
  have he : P.normalEquiv.symm (P.action omega t) =
      (P.pair.action omega : MulAut P.normal) (P.normalEquiv.symm t) := by
    apply P.normalEquiv.injective
    rw [P.normalEquiv.apply_symm_apply]
    simpa only [P.normalEquiv.apply_symm_apply] using
      P.action_on_normal omega (P.normalEquiv.symm t)
  apply Subtype.ext
  calc
    _ = quotientMap (ambientKernel rho P W) omega *
        quotientMap (ambientKernel rho P W) (P.normalEquiv.symm t : P.ambient) *
        (quotientMap (ambientKernel rho P W) omega)⁻¹ :=
      (quotientPair rho P W hW).action_conjugation _ _
    _ = quotientMap (ambientKernel rho P W)
        (omega * (P.normalEquiv.symm t : P.ambient) * omega⁻¹) := by
      simp only [map_mul, map_inv]
    _ = quotientMap (ambientKernel rho P W)
        ((P.pair.action omega : MulAut P.normal) (P.normalEquiv.symm t) : P.ambient) :=
      congrArg (quotientMap (ambientKernel rho P W))
        (P.pair.action_conjugation omega (P.normalEquiv.symm t)).symm
    _ = _ := by
      change _ = quotientMap (ambientKernel rho P W)
        (P.normalEquiv.symm (P.action omega t) : P.ambient)
      rw [he]

end Feit.TypeAOriginalCentralQuotientR48
