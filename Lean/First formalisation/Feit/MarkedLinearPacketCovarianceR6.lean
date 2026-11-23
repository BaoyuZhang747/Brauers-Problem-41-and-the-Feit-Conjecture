import Feit.OrdinaryRestrictedPacketCovarianceR6
import Feit.MarkedLinearInflationPacketsR6
import Feit.MarkedProjectionAutomorphismsR6

/-! Actual marked GL coefficient and corrected graph automorphisms preserve
the inflated lower packet whenever the original Levi character has the stated
determinant-twist covariance. All subgroup and projection squares are proved;
the upstream character covariance is explicit, not individual fixedness. -/

noncomputable section
namespace Feit.MarkedLinearPacketCovarianceR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MarkedLinearInflationPacketsR6 FiniteHeisenbergIsomorphismR3
open OrdinaryCyclicPacketSumR6 OrdinaryRestrictedPacketCovarianceR6

variable (K : Type) [Field K] (l v : ℕ)
  (a : MulAut (ambient K l v))
  (hP : ∀ g, a g ∈ parabolic K l v ↔ g ∈ parabolic K l v)
  (hL : ∀ g, a g ∈ levi K l v ↔ g ∈ levi K l v)
  (hdet : ∀ g, (a g).val.det = 1 ↔ g.val.det = 1)

def parabolicAutomorphism : MulAut (parabolic K l v) := restriction _ _ a hP
def leviAutomorphism : MulAut (levi K l v) := restriction _ _ a hL

include hdet in
theorem parabolicSpecial_preserved (g : parabolic K l v) :
    parabolicAutomorphism K l v a hP g ∈ parabolicSpecial K l v ↔
      g ∈ parabolicSpecial K l v := by
  change Matrix.GeneralLinearGroup.det (a g.val) = 1 ↔
    Matrix.GeneralLinearGroup.det g.val = 1
  rw [Units.ext_iff, Units.ext_iff]
  exact hdet g.val

include hdet in
theorem leviSpecial_preserved (g : levi K l v) :
    leviAutomorphism K l v a hL g ∈ leviSpecial K l v ↔
      g ∈ leviSpecial K l v := by
  change Matrix.GeneralLinearGroup.det (a g.val) = 1 ↔
    Matrix.GeneralLinearGroup.det g.val = 1
  rw [Units.ext_iff, Units.ext_iff]
  exact hdet g.val

def lowerAutomorphism : MulAut (parabolicSpecial K l v) :=
  lowerParabolic _ (parabolicAutomorphism K l v a hP)
    (parabolicSpecial_preserved K l v a hP hdet)

variable [Finite K]

theorem exists_same_packet
    (hprojection : ∀ g : parabolic K l v,
      (leviProjection K l v (parabolicAutomorphism K l v a hP g)).val =
        a (leviProjection K l v g).val)
    (psi : Irr (levi K l v)) (ell : Kˣ →* ℂˣ)
    (hcov : Irr.automorphism (leviAutomorphism K l v a hL) psi =
      psi.twist (ell.comp (Matrix.GeneralLinearGroup.det.comp (levi K l v).subtype)))
    (theta : Packet (leviSpecial K l v) psi) :
    ∃ beta : Packet (leviSpecial K l v) psi,
      Irr.automorphism (lowerAutomorphism K l v a hP hdet)
        (packetEquiv K l v psi theta).val = (packetEquiv K l v psi beta).val := by
  apply OrdinaryRestrictedPacketCovarianceR6.exists_same_packet
    (parabolicSpecial K l v) (leviSpecial K l v)
    (parabolicAutomorphism K l v a hP) (leviAutomorphism K l v a hL)
    (parabolicSpecial_preserved K l v a hP hdet)
    (leviSpecial_preserved K l v a hL hdet)
    (leviProjection K l v) (specialProjection K l v)
    (specialProjection_square K l v) (fun g => Subtype.ext (hprojection g))
    (leviProjection_surjective K l v) (specialProjection_surjective K l v)
    psi _ _ hcov theta
  intro g
  change ell (Matrix.GeneralLinearGroup.det g.val.val) = 1
  rw [show Matrix.GeneralLinearGroup.det g.val.val = 1 from g.property, map_one]

theorem coefficients_same_packet (tau : K ≃+* K)
    (psi : Irr (levi K l v)) (ell : Kˣ →* ℂˣ)
    (hcov : Irr.automorphism
      (leviAutomorphism K l v (MatrixGraphFrobeniusR3.coefficients tau)
        (MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff K l v tau)) psi =
      psi.twist (ell.comp (Matrix.GeneralLinearGroup.det.comp (levi K l v).subtype)))
    (theta : Packet (leviSpecial K l v) psi) :
    ∃ beta : Packet (leviSpecial K l v) psi,
      Irr.automorphism
        (lowerAutomorphism K l v (MatrixGraphFrobeniusR3.coefficients tau)
          (MarkedLinearCoefficientAutomorphismsR6.parabolic_mem_iff K l v tau)
          (MarkedLinearCoefficientAutomorphismsR6.determinant_one_iff K l v tau))
        (packetEquiv K l v psi theta).val = (packetEquiv K l v psi beta).val :=
  exists_same_packet K l v _
    (MarkedLinearCoefficientAutomorphismsR6.parabolic_mem_iff K l v tau)
    (MarkedLinearCoefficientAutomorphismsR6.levi_mem_iff K l v tau)
    (MarkedLinearCoefficientAutomorphismsR6.determinant_one_iff K l v tau)
    (MarkedLinearCoefficientAutomorphismsR6.projection_coefficients K l v tau)
    psi ell hcov theta

theorem graph_same_packet
    (psi : Irr (levi K l v)) (ell : Kˣ →* ℂˣ)
    (hcov : Irr.automorphism
      (leviAutomorphism K l v (MarkedLinearGraphAutomorphismR6.graph K l v)
        (MarkedLinearGraphAutomorphismR6.levi_mem_iff K l v)) psi =
      psi.twist (ell.comp (Matrix.GeneralLinearGroup.det.comp (levi K l v).subtype)))
    (theta : Packet (leviSpecial K l v) psi) :
    ∃ beta : Packet (leviSpecial K l v) psi,
      Irr.automorphism
        (lowerAutomorphism K l v (MarkedLinearGraphAutomorphismR6.graph K l v)
          (MarkedLinearGraphAutomorphismR6.parabolic_mem_iff K l v)
          (MarkedLinearGraphAutomorphismR6.determinant_one_iff K l v))
        (packetEquiv K l v psi theta).val = (packetEquiv K l v psi beta).val :=
  exists_same_packet K l v _
    (MarkedLinearGraphAutomorphismR6.parabolic_mem_iff K l v)
    (MarkedLinearGraphAutomorphismR6.levi_mem_iff K l v)
    (MarkedLinearGraphAutomorphismR6.determinant_one_iff K l v)
    (MarkedProjectionAutomorphismsR6.linear_graph K l v) psi ell hcov theta

end Feit.MarkedLinearPacketCovarianceR6
