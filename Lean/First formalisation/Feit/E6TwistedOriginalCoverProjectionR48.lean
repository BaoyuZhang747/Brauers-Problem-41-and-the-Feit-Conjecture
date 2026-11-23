import Feit.E6TwistedOriginalAmbientR46
import Feit.E6OriginalCoverPacketTransportR46

/-! The prescribed twisted E6 cover, viewed inside the literal normal
subgroup. This is the same projection used by the full-Aut and matched
callers, with its codomain restricted, rather than a second cover input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedOriginalCoverProjectionR48
open CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46

variable {G N : Type} [Group G] [Finite G] [Group N]
  (phi : MulAut G) (S : Subgroup G) (pi : N →* S)

def packetProjection : N →* (originalS phi S).subgroupOf (normal phi) :=
  (Subgroup.subgroupOfEquivOfLe (originalS_le_normal phi S)).symm.toMonoidHom.comp
    (originalProjection phi S pi)

theorem packetProjection_surjective (hpi : Function.Surjective pi) :
    Function.Surjective (packetProjection phi S pi) :=
  (Subgroup.subgroupOfEquivOfLe (originalS_le_normal phi S)).symm.surjective.comp
    (originalProjection_surjective phi S pi hpi)

theorem packetProjection_value (n : N) :
    (packetProjection phi S pi n : normal phi) = normalEquiv phi (pi n : G) :=
  originalProjection_in_normal phi S pi n

theorem packetProjection_kernel : (packetProjection phi S pi).ker = pi.ker := by
  ext n
  change (Subgroup.subgroupOfEquivOfLe (originalS_le_normal phi S)).symm
    (originalProjection phi S pi n) = 1 ↔ pi n = 1
  rw [← map_one (Subgroup.subgroupOfEquivOfLe (originalS_le_normal phi S)).symm]
  rw [(Subgroup.subgroupOfEquivOfLe (originalS_le_normal phi S)).symm.injective.eq_iff]
  change n ∈ (originalProjection phi S pi).ker ↔ n ∈ pi.ker
  rw [originalProjection_kernel]

end Feit.E6TwistedOriginalCoverProjectionR48
