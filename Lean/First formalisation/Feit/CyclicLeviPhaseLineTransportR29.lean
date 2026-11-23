import Feit.CuspidalSignedVirtualBridgeR29
import Feit.CyclicLeviCharacterLineR28

/-! Transport a proved quotient response to the actual original cyclic group E.
The original generator and its value are preserved by the established eta and
ambient quotient equivalences. No coefficient or extension input is introduced. -/
noncomputable section
namespace Feit.CyclicLeviPhaseLineTransportR29
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)

local notation "HL" => carrier phi L 1
local notation "NL" => Subgroup.subgroupOf (lower phi L) (carrier phi L 1)

def line (ell : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    HL ⧸ NL →* cyclotomicClosureˣ) : Subgroup.zpowers phi →* ℂˣ := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  exact (transportedLine phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl
    (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))
    (CuspidalSignedVirtualBridgeR29.complexLine ell)).comp (quotientEquiv phi).symm.toMonoidHom

theorem line_mk (ell : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    HL ⧸ NL →* cyclotomicClosureˣ) (h : HL) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    line phi L hL ell (h : Ambient phi).right =
      CuspidalSignedVirtualBridgeR29.complexLine ell (QuotientGroup.mk' NL h) := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  change transportedLine phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl
    (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))
    (CuspidalSignedVirtualBridgeR29.complexLine ell)
    ((quotientEquiv phi).symm (h : Ambient phi).right) = _
  rw [← quotientEquiv_mk phi (h : Ambient phi), MulEquiv.symm_apply_apply]
  exact CyclicLiftQuotientR14.transportedLine_mk phi L 1 hL (Subgroup.one_mem _)
    (orderOf phi) rfl (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))
    (CuspidalSignedVirtualBridgeR29.complexLine ell) h

theorem line_generator (ell : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    HL ⧸ NL →* cyclotomicClosureˣ) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    line phi L hL ell (generatorAut phi) = CuspidalSignedVirtualBridgeR29.complexLine ell
      (QuotientGroup.mk' NL (CyclicLiftQuotientR14.generator phi L 1)) := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  change transportedLine phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl
    (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))
    (CuspidalSignedVirtualBridgeR29.complexLine ell)
    ((quotientEquiv phi).symm (generatorAut phi)) = _
  rw [← quotientEquiv_generator phi, MulEquiv.symm_apply_apply]
  exact CyclicLiftQuotientR14.transportedLine_generator phi L 1 hL (Subgroup.one_mem _)
    (orderOf phi) rfl (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))
    (CuspidalSignedVirtualBridgeR29.complexLine ell)

theorem coefficient_return (X : Irr HL) (hA : BrauerRealisationInput HL)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      HL ⧸ NL →* cyclotomicClosureˣ)
    (hX : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
      Irr.galoisConjugate hA tau X = X.twist
        ((CuspidalSignedVirtualBridgeR29.complexLine ell).comp (QuotientGroup.mk' NL)))
    (h : HL) :
    (tau (X.closureValue h) : ℂ) = (line phi L hL ell (h : Ambient phi).right : ℂ) * X h := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  have hv := congrArg (fun Y : Irr HL => Y h) hX
  rw [Irr.galoisConjugate_apply, Irr.twist_apply] at hv
  rw [line_mk]
  exact hv

end Feit.CyclicLeviPhaseLineTransportR29
