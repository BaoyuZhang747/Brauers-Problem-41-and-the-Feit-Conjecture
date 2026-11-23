import Feit.SquareOrbitPolynomialInjectionR6
import Feit.SquareOrbitPolynomialVariableStabilityR6
import Feit.MultialphabetSchurInjectionR6
import Feit.ScalarOrbitSchurVariableLabelsR6
import Feit.SignedCharacterCoordinateTransferR6

/-! A genuine basis transfer of the old fold is the literal larger-alphabet
fold of zero-extended lower point partitions. Both changes are proved:
variable stability and actual orbit-alphabet injection. The generic premise
identifies the actual point labels of the chosen index equivalence, to be
discharged by the same-psi common-level scalar theorem in applications. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SquareOrbitFoldTransferR6
open MvPolynomial Function BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open FinitePermutationOrbitInjectionR6 SquareOrbitPolynomialR6
open MultialphabetSchurBasisR6 MultialphabetHLVariableStabilityR6

variable {X Y : Type} [Finite X] [Finite Y]
  (f : Equiv.Perm X) (g : Equiv.Perm Y) (j : X → Y)
  (hj : Injective j) (hs : Semiconj j f g)
local instance oldOrbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance newOrbitFintype : Fintype (Orbits g) := Fintype.ofFinite _
local instance oldSquareFintype : Fintype (Orbits (f^2)) := Fintype.ofFinite _
local instance newSquareFintype : Fintype (Orbits (g^2)) := Fintype.ofFinite _

variable (P : X → YoungDiagram) (hP : ∀x,P ((f^2) x)=P x)
  (m n : ℕ) (hNm : 2*lowerRank f (descend (f^2) P hP)≤m) (hmn : m≤n)
  (e : Index (orbitDegree f) m (2*lowerRank f (descend (f^2) P hP)) ≃
    Index (orbitDegree g) n (2*lowerRank f (descend (f^2) P hP)))
  (hpoints : ∀i,points g (ScalarOrbitSchurLabelsR6.ofIndex g n _ (e i))=
    FinitePointPartitionInjectionR6.push j (points f (ScalarOrbitSchurLabelsR6.ofIndex f m _ i)))
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

include hpoints hNm hmn in
theorem transfer_vector_val :
    (SignedCharacterCoordinateTransferR6.transfer
      (basis h hb ht ℂ (orbitDegree f) m _ (orbitDegree_pos f))
      (basis h hb ht ℂ (orbitDegree g) n _ (orbitDegree_pos g)) e
      (vector f (descend (f^2) P hP) ℂ m)).val =
    polynomial g
      (descend (g^2) (FinitePointPartitionInjectionR6.push j P)
        (FinitePointPartitionInjectionR6.push_invariant j hj P (f^2) (g^2)
          (square_semiconj f g j hs) hP)) ℂ n := by
  let r := 2*lowerRank f (descend (f^2) P hP)
  let Bm := basis h hb ht ℂ (orbitDegree f) m r (orbitDegree_pos f)
  let Bn := basis h hb ht ℂ (orbitDegree f) n r (orbitDegree_pos f)
  let Bg := basis h hb ht ℂ (orbitDegree g) n r (orbitDegree_pos g)
  let E := indexEquiv (orbitDegree f) m n r hNm hmn
  let T := SignedCharacterCoordinateTransferR6.transfer Bm Bg e
  let ren := MvPolynomial.rename (R:=ℂ)
    (fun z : Orbits f × Fin n => (orbitMap f g j hj hs z.1,z.2))
  have hbasis (b : Index (orbitDegree f) n r) : (Bg (e (E b))).val=ren (Bn b).val := by
    apply MultialphabetSchurInjectionR6.basis_val f g j hj hs n r b (e (E b)) _ ℂ h hb ht
    rw [hpoints,ScalarOrbitSchurVariableLabelsR6.points_truncate f m n r hNm hmn b]
  have hsmall := congrArg (fun V => (T V).val)
    (Bm.sum_repr (vector f (descend (f^2) P hP) ℂ m))
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul] at hsmall
  simp only [T,SignedCharacterCoordinateTransferR6.transfer_basis] at hsmall
  have hbig := congrArg (fun V : MultialphabetSymmetricCoordinatesR3.space ℂ (orbitDegree f) n r =>
    ren V.val) (Bn.sum_repr (vector f (descend (f^2) P hP) ℂ n))
  simp only [Submodule.coe_sum,Submodule.coe_smul,MvPolynomial.smul_eq_C_mul,
    map_sum,map_mul,rename_C] at hbig
  have hc (b : Index (orbitDegree f) n r) :
      Bn.repr (vector f (descend (f^2) P hP) ℂ n) b =
      Bm.repr (vector f (descend (f^2) P hP) ℂ m) (E b) :=
    SquareOrbitPolynomialVariableStabilityR6.coefficients_truncate ℂ f (descend (f^2) P hP)
      h hb ht m n hNm hmn b
  simp_rw [hc,← hbasis] at hbig
  rw [← E.sum_comp] at hsmall
  have he : (T (vector f (descend (f^2) P hP) ℂ m)).val=
      ren (vector f (descend (f^2) P hP) ℂ n).val := by
    rw [← hsmall]
    simpa only [MvPolynomial.smul_eq_C_mul,ren,rename_C] using hbig
  change (T (vector f (descend (f^2) P hP) ℂ m)).val=_
  rw [he,vector_val]
  exact (SquareOrbitPolynomialInjectionR6.polynomial_push f g j hj hs P hP ℂ n).symm

end Feit.SquareOrbitFoldTransferR6
