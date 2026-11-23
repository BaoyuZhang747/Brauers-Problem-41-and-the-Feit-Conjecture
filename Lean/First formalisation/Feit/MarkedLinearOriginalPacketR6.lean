import Feit.MarkedLinearRetainedPacketR6
import Feit.OrdinaryKernelSubgroupCoordinatesR6
import Feit.OrdinaryIntersectionPacketCovarianceR6

/-! The same inflated Levi constituent on the original SL parabolic.
The actual kernel and intersection equivalences intertwine the retained
lift action with the literal restricted original automorphism. -/

noncomputable section
namespace Feit.MarkedLinearOriginalPacketR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearInflationPacketsR6 MarkedLinearRetainedPacketR6
open OrdinaryCyclicPacketSumR6 OrdinarySurjectiveInflationR6
open OrdinaryKernelSubgroupCoordinatesR6 OrdinaryIntersectionPacketCovarianceR6
open OrdinaryInductionPacketTotalR6 SelectorStabilizerGeometryR2

variable (K : Type) [Field K] [Finite K] (l v : ℕ)

def originalEquiv : specialParabolic K l v ≃* parabolicSpecial K l v :=
  (subgroupEquiv Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) (parabolic K l v)).trans
    (intersectionEquiv (parabolic K l v) Matrix.GeneralLinearGroup.det.ker)

theorem originalEquiv_val (u : specialParabolic K l v) :
    (originalEquiv K l v u).val.val=Matrix.SpecialLinearGroup.toGL u.val := rfl

def originalInflated (beta : Irr (MarkedLinearInflationPacketsR6.leviSpecial K l v)) :
    Irr (specialParabolic K l v) :=
  originalCharacter Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index l v)) (parabolic K l v)
    (inflatedCharacter (parabolic K l v) Matrix.GeneralLinearGroup.det.ker
      (MarkedLinearInflationPacketsR6.leviSpecial K l v)
      (specialProjection K l v) (specialProjection_surjective K l v) beta)

theorem originalInflated_pullback (beta : Irr (MarkedLinearInflationPacketsR6.leviSpecial K l v)) :
    originalInflated K l v beta=VirtualFiberProduct.pullbackIrr (originalEquiv K l v)
      (inflate (specialProjection K l v) (specialProjection_surjective K l v) beta) := by
  apply Irr.ext
  intro u
  exact (VirtualFiberProduct.pullbackIrr_apply _ _ u).trans
    ((VirtualFiberProduct.pullbackIrr_apply _ _ _).trans
      (VirtualFiberProduct.pullbackIrr_apply (originalEquiv K l v)
        (inflate (specialProjection K l v) (specialProjection_surjective K l v) beta) u).symm)

variable (b : BKNT.subgroupAutomorphisms (specialParabolic K l v))
  (E : MulAut (ambient K l v))
  (hE : ∀ x, E (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x))
  (EP : MulAut (parabolic K l v)) (hEP : ∀ t, (EP t).val=E t.val)

theorem action_square (u : specialParabolic K l v) :
    originalEquiv K l v (restrictionHom (specialParabolic K l v) b u)=
      lowerAction K l v b E hE EP hEP (originalEquiv K l v u) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [lowerAction_toGL K l v b E hE EP hEP _ u.val (originalEquiv_val K l v u)]
  rfl

theorem original_same_packet (psi : Irr (levi K l v))
    (theta beta : Packet (MarkedLinearInflationPacketsR6.leviSpecial K l v) psi)
    (hpacket : Irr.automorphism (lowerAction K l v b E hE EP hEP)
      (packetEquiv K l v psi theta).val=(packetEquiv K l v psi beta).val) :
    Irr.automorphism (restrictionHom (specialParabolic K l v) b)
      (originalInflated K l v theta.val)=originalInflated K l v beta.val := by
  rw [originalInflated_pullback,originalInflated_pullback,
    pullback_automorphism (originalEquiv K l v)
      (restrictionHom (specialParabolic K l v) b) (lowerAction K l v b E hE EP hEP)
      (action_square K l v b E hE EP hEP)]
  exact congrArg (VirtualFiberProduct.pullbackIrr (originalEquiv K l v)) hpacket

end Feit.MarkedLinearOriginalPacketR6
