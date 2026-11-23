import Feit.SquareOrbitFoldTransferR6
import Feit.UnitaryCommonScalarTransferR6
import Feit.UnitaryMixedPureCoordinateExpansionR6

/-! The transferred original pure fold is the literal folded polynomial on
any larger common torus and stable alphabet. Its lower point partitions
are the actual included old points, extended by zero. The index comparison
is discharged by the proved same-psi scalar/norm transport. No HC, marked
coefficient, or polynomial-compatibility premise is added by this theorem. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryCommonFoldPolynomialR6
open Function BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open FinitePermutationOrbitInjectionR6 SquareOrbitPolynomialR6
open MultialphabetSchurBasisR6 UnitaryCommonSchurLabelsR6
open UnitaryCommonCharacterCoordinatesR6 UnitaryCommonCoordinateTransferR6
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3

section Cast
variable {X Y : Type} [Finite X] [Finite Y]
  (f : Equiv.Perm X) (g : Equiv.Perm Y) (j : X → Y) (hj : Injective j) (hs : Semiconj j f g)
local instance oldOrbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance newOrbitFintype : Fintype (Orbits g) := Fintype.ofFinite _
local instance oldSquareFintype : Fintype (Orbits (f^2)) := Fintype.ofFinite _
local instance newSquareFintype : Fintype (Orbits (g^2)) := Fintype.ofFinite _

private theorem transfer_cast_vector_val (P : X → YoungDiagram) (hP : ∀x,P ((f^2) x)=P x)
    (m n r : ℕ) (hr : 2*lowerRank f (descend (f^2) P hP)=r) (hm : r≤m) (hmn : m≤n)
    (e : MultialphabetSchurBasisR6.Index (orbitDegree f) m r ≃
      MultialphabetSchurBasisR6.Index (orbitDegree g) n r)
    (hpoints : ∀i,points g (ScalarOrbitSchurLabelsR6.ofIndex g n r (e i))=
      FinitePointPartitionInjectionR6.push j (points f (ScalarOrbitSchurLabelsR6.ofIndex f m r i)))
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h) :
    (SignedCharacterCoordinateTransferR6.transfer
      (MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree f) m r (orbitDegree_pos f))
      (MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree g) n r (orbitDegree_pos g)) e
      (hr ▸ vector f (descend (f^2) P hP) ℂ m)).val =
    polynomial g (descend (g^2) (FinitePointPartitionInjectionR6.push j P)
      (FinitePointPartitionInjectionR6.push_invariant j hj P (f^2) (g^2)
        (square_semiconj f g j hs) hP)) ℂ n := by
  subst r
  exact SquareOrbitFoldTransferR6.transfer_vector_val f g j hj hs P hP m n hm hmn e hpoints h hb ht
end Cast

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (l N : ℕ) (hn : 2*l≤N)

local notation "phi" => inverseFrobenius F L
local notation "d" => UnitaryPureHCLabelsR6.level l
local notation "f" => UnitaryCommonSchurLabelsR6.permutation F L (2*l)
local notation "g" => UnitaryCommonSchurLabelsR6.permutation F L N
local notation "j" => DivisorTorusPairingR4.inclusion phi (period (2*l)) (period N)
  (UnitaryCommonScalarTransferR6.period_dvd (2*l) N hn)

local instance lowerSquareFinite : Finite (fixedTorus (phi^2) d) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)
local instance pureUpperFinite : Finite (fixedTorus phi (2*d)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (FiniteTorusDualLabelsR3.commonLevel_pos (2*l)))).to_subtype

variable (alpha : UnitaryPureHCLabelsR6.LowerLabel F K L hquad e l)
local notation "P" => SourceSquareOrbitLabelsR6.pointPartition L phi d l
  (UnitaryPureHCLabelsR6.lowerScalar F K L hquad e p psi l alpha)
local notation "hP" => SourceSquareOrbitLabelsR6.pointPartition_square L phi d l
  (UnitaryPureHCLabelsR6.lowerScalar F K L hquad e p psi l alpha)

theorem inclusion_semiconj : Semiconj j f g := fun _ => Subtype.ext rfl

def includedLowerPoints : fixedTorus phi (period N) → YoungDiagram :=
  FinitePointPartitionInjectionR6.push j P

theorem includedLowerPoints_square (x : fixedTorus phi (period N)) :
    includedLowerPoints F K L hquad e p psi l N hn alpha ((g^2) x)=
      includedLowerPoints F K L hquad e p psi l N hn alpha x :=
  FinitePointPartitionInjectionR6.push_invariant j
    (DivisorTorusPairingR4.inclusion_injective phi (period (2*l)) (period N) _)
    P (f^2) (g^2) (square_semiconj f g j (inclusion_semiconj F L l N hn)) hP x

def foldPolynomial : MvPolynomial (Orbits g × Fin N) ℂ :=
  polynomial g
    (descend (g^2) (includedLowerPoints F K L hquad e p psi l N hn alpha)
      (includedLowerPoints_square F K L hquad e p psi l N hn alpha)) ℂ N

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

theorem transfer_fold_val :
    (transfer F L p psi (2*l) N (2*l) le_rfl hn h hb ht
      (UnitaryPureHCLabelsR6.foldVector F K L hquad e p psi l alpha)).val =
      foldPolynomial F K L hquad e p psi l N hn alpha := by
  have hr : 2*lowerRank f (descend (f^2) P hP)=2*l :=
    congrArg (fun r => 2*r) (SourceSquareOrbitLabelsR6.lowerRank_eq L phi d l
      (UnitaryPureHCLabelsR6.lowerScalar F K L hquad e p psi l alpha))
  exact transfer_cast_vector_val f g j
    (DivisorTorusPairingR4.inclusion_injective phi (period (2*l)) (period N) _)
    (inclusion_semiconj F L l N hn) P hP (2*l) N (2*l) hr le_rfl hn
    (indexEquiv F L p psi (2*l) N (2*l) le_rfl hn)
    (UnitaryCommonScalarTransferR6.points_index F L p psi (2*l) N (2*l) le_rfl hn hn)
    h hb ht

theorem commonFold_val (v : ℕ) :
    (UnitaryMixedPureCoordinateExpansionR6.commonFold F K L hquad e p psi h hb ht l v alpha).val =
      foldPolynomial F K L hquad e p psi l (2*l+v) (Nat.le_add_right _ _) alpha :=
  transfer_fold_val F K L hquad e p psi l (2*l+v) (Nat.le_add_right _ _) alpha h hb ht

end Feit.UnitaryCommonFoldPolynomialR6
