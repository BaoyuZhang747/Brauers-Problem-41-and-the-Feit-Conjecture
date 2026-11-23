import Feit.MarkedLinearRetainedLowerR6
import Feit.OrdinaryRestrictedPacketCovarianceR6

/-! The actual chosen linear lift acts on the original lower inflation
packet through its induced Levi quotient. The remaining character covariance
is explicit here; no preservation of the chosen Levi by the ambient lift is
assumed. The literal square with the original SL automorphism is retained. -/

noncomputable section
namespace Feit.MarkedLinearRetainedPacketR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearInflationPacketsR6
open OrdinaryCyclicPacketSumR6 OrdinaryRestrictedPacketCovarianceR6

variable (K : Type) [Field K] [Finite K] (l v : ℕ)
  (b : BKNT.subgroupAutomorphisms (specialParabolic K l v))
  (E : MulAut (ambient K l v))
  (hE : ∀ x, E (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x))
  (EP : MulAut (parabolic K l v)) (hEP : ∀ t, (EP t).val=E t.val)

def lowerAction : MulAut (parabolicSpecial K l v) :=
  lowerParabolic _ EP
    (MarkedLinearRetainedLowerR6.lower_parabolic_mem_iff K l v b E hE EP hEP)

theorem lowerAction_val (g : parabolicSpecial K l v) :
    (lowerAction K l v b E hE EP hEP g).val.val=E g.val.val := hEP g.val

theorem lowerAction_toGL (g : parabolicSpecial K l v)
    (x : Matrix.SpecialLinearGroup (Index l v) K)
    (hx : g.val.val=Matrix.SpecialLinearGroup.toGL x) :
    (lowerAction K l v b E hE EP hEP g).val.val=
      Matrix.SpecialLinearGroup.toGL (b.val x) := by
  rw [lowerAction_val,hx,hE]

variable (EL : MulAut (levi K l v))
  (hsquare : ∀ t, leviProjection K l v (EP t)=EL (leviProjection K l v t))

include hsquare in
theorem exists_same_packet (psi : Irr (levi K l v)) (ell : Kˣ →* ℂˣ)
    (hcov : Irr.automorphism EL psi=
      psi.twist (ell.comp (Matrix.GeneralLinearGroup.det.comp (levi K l v).subtype)))
    (theta : Packet (MarkedLinearInflationPacketsR6.leviSpecial K l v) psi) :
    ∃ beta : Packet (MarkedLinearInflationPacketsR6.leviSpecial K l v) psi,
      Irr.automorphism (lowerAction K l v b E hE EP hEP)
        (packetEquiv K l v psi theta).val=(packetEquiv K l v psi beta).val := by
  apply OrdinaryRestrictedPacketCovarianceR6.exists_same_packet
    (parabolicSpecial K l v) (MarkedLinearInflationPacketsR6.leviSpecial K l v) EP EL
    (MarkedLinearRetainedLowerR6.lower_parabolic_mem_iff K l v b E hE EP hEP)
    (MarkedLinearRetainedLowerR6.lower_levi_mem_iff K l v b E hE EP hEP EL hsquare)
    (leviProjection K l v) (specialProjection K l v)
    (specialProjection_square K l v) hsquare
    (leviProjection_surjective K l v) (specialProjection_surjective K l v)
    psi _ _ hcov theta
  intro g
  change ell (Matrix.GeneralLinearGroup.det g.val.val)=1
  rw [show Matrix.GeneralLinearGroup.det g.val.val=1 from g.property,map_one]

end Feit.MarkedLinearRetainedPacketR6
