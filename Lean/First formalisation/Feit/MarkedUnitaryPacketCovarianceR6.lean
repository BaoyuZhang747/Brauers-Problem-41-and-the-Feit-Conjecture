import Feit.OrdinaryRestrictedPacketCovarianceR6
import Feit.MarkedUnitaryInflationPacketsR6
import Feit.MarkedProjectionAutomorphismsR6

/-! Actual marked GU coefficient and corrected graph automorphisms preserve
the same inflated determinant-one packet from the original Levi character's
norm-one determinant-twist covariance. No individual fixedness is supplied. -/

noncomputable section
namespace Feit.MarkedUnitaryPacketCovarianceR6
open MarkedLinearParabolicGeometryR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryFlagR6 MarkedUnitaryParabolicProjectionR6
open MarkedUnitaryDeterminantR6 MarkedUnitarySpecialProjectionR6
open MarkedUnitaryInflationPacketsR6 FiniteHeisenbergIsomorphismR3
open OrdinaryCyclicPacketSumR6 OrdinaryRestrictedPacketCovarianceR6
open CenteredUnitaryScalarCentralizerR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)
  (a : MulAut (ambient K l v))
  (hP : ∀ g, a g ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v ↔
    g ∈ MarkedUnitaryFlagR6.parabolic F K hquad l v)
  (hL : ∀ g, a g ∈ unitaryLevi F K hquad l v ↔ g ∈ unitaryLevi F K hquad l v)
  (hdet : ∀ g, (a g).val.det = 1 ↔ g.val.det = 1)

local instance finiteParabolic : Finite (MarkedUnitaryFlagR6.parabolic F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteLevi : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def parabolicAutomorphism : MulAut (MarkedUnitaryFlagR6.parabolic F K hquad l v) :=
  restriction _ _ a hP
def leviAutomorphism : MulAut (unitaryLevi F K hquad l v) := restriction _ _ a hL

include hdet in
theorem parabolicSpecial_preserved (g : MarkedUnitaryFlagR6.parabolic F K hquad l v) :
    parabolicAutomorphism F K hquad l v a hP g ∈ parabolicSpecial F K hquad l v ↔
      g ∈ parabolicSpecial F K hquad l v := by
  rw [mem_parabolicSpecial_iff, mem_parabolicSpecial_iff]
  exact hdet g.val

include hdet in
theorem leviSpecial_preserved (g : unitaryLevi F K hquad l v) :
    leviAutomorphism F K hquad l v a hL g ∈ leviSpecial F K hquad l v ↔
      g ∈ leviSpecial F K hquad l v := by
  rw [mem_leviSpecial_iff, mem_leviSpecial_iff]
  exact hdet g.val

def lowerAutomorphism : MulAut (parabolicSpecial F K hquad l v) :=
  lowerParabolic _ (parabolicAutomorphism F K hquad l v a hP)
    (parabolicSpecial_preserved F K hquad l v a hP hdet)

theorem exists_same_packet
    (hprojection : ∀ g : MarkedUnitaryFlagR6.parabolic F K hquad l v,
      (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v
        (parabolicAutomorphism F K hquad l v a hP g)).val =
        a (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v g).val)
    (psi : Irr (unitaryLevi F K hquad l v)) (ell : normOneUnits F K hquad →* ℂˣ)
    (hcov : Irr.automorphism (leviAutomorphism F K hquad l v a hL) psi =
      psi.twist (ell.comp (leviDet F K hquad l v)))
    (theta : Packet (leviSpecial F K hquad l v) psi) :
    ∃ beta : Packet (leviSpecial F K hquad l v) psi,
      Irr.automorphism (lowerAutomorphism F K hquad l v a hP hdet)
        (packetEquiv F K hquad l v psi theta).val =
        (packetEquiv F K hquad l v psi beta).val := by
  apply OrdinaryRestrictedPacketCovarianceR6.exists_same_packet
    (parabolicSpecial F K hquad l v) (leviSpecial F K hquad l v)
    (parabolicAutomorphism F K hquad l v a hP) (leviAutomorphism F K hquad l v a hL)
    (parabolicSpecial_preserved F K hquad l v a hP hdet)
    (leviSpecial_preserved F K hquad l v a hL hdet)
    (MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v)
    (specialProjection F K hquad l v) (specialProjection_square F K hquad l v)
    (fun g => Subtype.ext (hprojection g))
    (leviProjection_surjective F K hquad l v) (specialProjection_surjective F K hquad l v)
    psi _ _ hcov theta
  intro g
  change ell (leviDet F K hquad l v g.val) = 1
  rw [show leviDet F K hquad l v g.val = 1 from g.property, map_one]

theorem coefficients_same_packet (tau : K ≃+* K)
    (psi : Irr (unitaryLevi F K hquad l v)) (ell : normOneUnits F K hquad →* ℂˣ)
    (hcov : Irr.automorphism
      (leviAutomorphism F K hquad l v (MatrixGraphFrobeniusR3.coefficients tau)
        (MarkedUnitaryAutomorphismsR6.coefficients_levi_iff F K hquad l v tau)) psi =
      psi.twist (ell.comp (leviDet F K hquad l v)))
    (theta : Packet (leviSpecial F K hquad l v) psi) :
    ∃ beta : Packet (leviSpecial F K hquad l v) psi,
      Irr.automorphism
        (lowerAutomorphism F K hquad l v (MatrixGraphFrobeniusR3.coefficients tau)
          (MarkedUnitaryAutomorphismsR6.coefficients_parabolic_iff F K hquad l v tau)
          (MarkedLinearCoefficientAutomorphismsR6.determinant_one_iff K l v tau))
        (packetEquiv F K hquad l v psi theta).val =
        (packetEquiv F K hquad l v psi beta).val :=
  exists_same_packet F K hquad l v _
    (MarkedUnitaryAutomorphismsR6.coefficients_parabolic_iff F K hquad l v tau)
    (MarkedUnitaryAutomorphismsR6.coefficients_levi_iff F K hquad l v tau)
    (MarkedLinearCoefficientAutomorphismsR6.determinant_one_iff K l v tau)
    (MarkedProjectionAutomorphismsR6.unitary_coefficients F K hquad l v tau)
    psi ell hcov theta

theorem graph_same_packet
    (psi : Irr (unitaryLevi F K hquad l v)) (ell : normOneUnits F K hquad →* ℂˣ)
    (hcov : Irr.automorphism
      (leviAutomorphism F K hquad l v (MarkedLinearGraphAutomorphismR6.graph K l v)
        (MarkedUnitaryAutomorphismsR6.graph_levi_iff F K hquad l v)) psi =
      psi.twist (ell.comp (leviDet F K hquad l v)))
    (theta : Packet (leviSpecial F K hquad l v) psi) :
    ∃ beta : Packet (leviSpecial F K hquad l v) psi,
      Irr.automorphism
        (lowerAutomorphism F K hquad l v (MarkedLinearGraphAutomorphismR6.graph K l v)
          (MarkedUnitaryAutomorphismsR6.graph_parabolic_iff F K hquad l v)
          (MarkedLinearGraphAutomorphismR6.determinant_one_iff K l v))
        (packetEquiv F K hquad l v psi theta).val =
        (packetEquiv F K hquad l v psi beta).val :=
  exists_same_packet F K hquad l v _
    (MarkedUnitaryAutomorphismsR6.graph_parabolic_iff F K hquad l v)
    (MarkedUnitaryAutomorphismsR6.graph_levi_iff F K hquad l v)
    (MarkedLinearGraphAutomorphismR6.determinant_one_iff K l v)
    (MarkedProjectionAutomorphismsR6.unitary_graph F K hquad l v) psi ell hcov theta

end Feit.MarkedUnitaryPacketCovarianceR6
