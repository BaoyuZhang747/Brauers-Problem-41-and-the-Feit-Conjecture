import Feit.TypeAOriginalCentralQuotientR48
import Feit.CyclotomicMatchedCharacterTransport

/-! The literal original T/W realization for the final Type A paragraph.
It uses the quotient of the existing matched ambient group, the prescribed
quotient map and the same descended character. The actor is precisely the
image induced by the original full character stabilizer, with its projection
diagram proved. No universal-cover or full quotient-automorphism input. -/
noncomputable section
set_option Elab.async false
namespace Feit.TypeAOriginalQuotientRealizationR48
open TypeAOriginalCentralQuotientR48 CyclotomicQuotientData CentralQuotientMatchedPair

variable {T : Type} [Group T] [Group.IsPerfect T] [IsCyclic (Subgroup.center T)]
  (rho : OrdinaryIrreducibleCharacter T)
  (P : CyclotomicMatchedPairRealization T rho rho.automorphismStabilizer)
  (W : Subgroup T) (hW : W ≤ Subgroup.center T ⊓ rho.representation.ker)

theorem quotientEquiv_projection (t : T) :
    letI := sourceKernelNormal rho W hW
    letI := ambientKernelNormal rho P W hW
    quotientEquiv rho P W hW (QuotientGroup.mk' W t) = originalProjection rho P W hW t := rfl

def quotientCharacter :
    letI := sourceKernelNormal rho W hW
    OrdinaryIrreducibleCharacter (T ⧸ W) := by
  letI := sourceKernelNormal rho W hW
  letI := ambientKernelNormal rho P W hW
  exact (descendedTheta P.pair (ambientKernel rho P W)
    (ambientKernel_le_centralKernel rho P W hW)).pullbackOfEquiv (quotientEquiv rho P W hW)

theorem quotientCharacter_inflates (t : T) :
    letI := sourceKernelNormal rho W hW
    (quotientCharacter rho P W hW).character (QuotientGroup.mk' W t) = rho.character t := by
  letI := sourceKernelNormal rho W hW
  letI := ambientKernelNormal rho P W hW
  change (descendedTheta P.pair (ambientKernel rho P W)
    (ambientKernel_le_centralKernel rho P W hW)).character
    (quotientEquiv rho P W hW (QuotientGroup.mk' W t)) = _
  rw [quotientEquiv_projection]
  exact original_character rho P W hW t

def quotientActor :
    letI := sourceKernelNormal rho W hW
    Subgroup (MulAut (T ⧸ W)) := by
  letI := sourceKernelNormal rho W hW
  letI := ambientKernelNormal rho P W hW
  exact (conjugationImage (normalImage (N := P.normal) (ambientKernel rho P W))).map
    (MulAut.congr (quotientEquiv rho P W hW).symm).toMonoidHom

/-- All four matched clauses on the literal original central quotient. -/
def realization :
    letI := sourceKernelNormal rho W hW
    CyclotomicMatchedPairRealization (T ⧸ W) (quotientCharacter rho P W hW)
      (quotientActor rho P W hW) := by
  letI := sourceKernelNormal rho W hW
  letI := ambientKernelNormal rho P W hW
  refine {
    ambient := P.ambient ⧸ ambientKernel rho P W
    normal := normalImage (N := P.normal) (ambientKernel rho P W)
    lower := lowerImage (H := P.lower) (ambientKernel rho P W)
    normalEquiv := (quotientEquiv rho P W hW).symm
    actionGroup := conjugationImage (normalImage (N := P.normal) (ambientKernel rho P W))
    pair := (quotientPair rho P W hW).withNormalCharacter
      ((quotientCharacter rho P W hW).pullbackOfEquiv (quotientEquiv rho P W hW).symm) ?_
    action_image := rfl }
  funext n
  change (descendedTheta P.pair (ambientKernel rho P W)
    (ambientKernel_le_centralKernel rho P W hW)).character
    (quotientEquiv rho P W hW ((quotientEquiv rho P W hW).symm n)) = _
  rw [(quotientEquiv rho P W hW).apply_symm_apply]

/-- The literal realization acts by exactly the original stabilizer action
on cosets. Surjectivity of its ambient quotient identifies the induced image. -/
theorem realization_action_projection (omega : P.ambient) (t : T) :
    letI := sourceKernelNormal rho W hW
    letI := ambientKernelNormal rho P W hW
    (realization rho P W hW).action (QuotientGroup.mk' (ambientKernel rho P W) omega)
      (QuotientGroup.mk' W t) = QuotientGroup.mk' W (P.action omega t) := by
  letI := sourceKernelNormal rho W hW
  letI := ambientKernelNormal rho P W hW
  apply (quotientEquiv rho P W hW).injective
  change quotientEquiv rho P W hW ((quotientEquiv rho P W hW).symm
    (((quotientPair rho P W hW).action (quotientMap (ambientKernel rho P W) omega) :
      MulAut (normalImage (N := P.normal) (ambientKernel rho P W)))
      (quotientEquiv rho P W hW (QuotientGroup.mk' W t)))) = _
  simp only [(quotientEquiv rho P W hW).apply_symm_apply, quotientEquiv_projection]
  exact quotient_action_projection rho P W hW omega t

end Feit.TypeAOriginalQuotientRealizationR48
