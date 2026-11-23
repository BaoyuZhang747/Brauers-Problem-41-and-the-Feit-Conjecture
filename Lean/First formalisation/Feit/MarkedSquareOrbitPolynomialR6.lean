import Feit.MarkedPointPartitionLabelsR6
import Feit.PermutationSquareCycleGeometryR6
import Feit.FiniteSignedAdamsSchurR6

/-! The literal outside-polynomial fold on the existing permutation-orbit
quotients. Relative Adams degrees are computed from the actual periods.
For the marked one-box labels an odd orbit contributes p_2 and an even
orbit contributes p_1 squared. This is polynomial geometry only: no
Harish-Chandra comparison or Schur multiplication coefficient is asserted. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MarkedSquareOrbitPolynomialR6
open BoundedPermutationOrbitsR3 PermutationSquareOrbitsR6
open PermutationSquareCycleGeometryR6 FinitePointPartitionLabelsR6
open MarkedPointPartitionLabelsR6 FiniteJacobiTrudiR3 MvPolynomial

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance squareOrbitFintype : Fintype (Orbits (f^2)) := Fintype.ofFinite _
local instance fiberFintype (o : Orbits f) :
    Fintype {q : Orbits (f^2) // fold f q=o} := Fintype.ofFinite _

def relativeDegree (q : Orbits (f^2)) : ℕ :=
  2*orbitDegree (f^2) q / orbitDegree f (fold f q)

theorem relativeDegree_odd (q : Orbits (f^2)) (ho : Odd (orbitDegree f (fold f q))) :
    relativeDegree f q=2 := by
  rw [relativeDegree,odd_fiber_degree f (fold f q) ho q rfl]
  exact Nat.mul_div_cancel 2 (FinitePointPartitionLabelsR6.orbitDegree_pos f _)

theorem relativeDegree_even (q : Orbits (f^2)) (he : Even (orbitDegree f (fold f q))) :
    relativeDegree f q=1 := by
  rw [relativeDegree,even_fiber_degree f (fold f q) he q rfl]
  rw [Nat.mul_div_cancel' he.two_dvd]
  exact Nat.div_self (FinitePointPartitionLabelsR6.orbitDegree_pos f _)

variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x) (Λ : YoungDiagram)

theorem outside_descend_fold (q : Orbits (f^2)) :
    descend (f^2) (outside P Λ) (outside_square_invariant P Λ f hP) q=
      if descend f P hP (fold f q)=Λ then oneBox else ⊥ := by
  induction q using Quotient.inductionOn with
  | h x => rfl

variable (R : Type*) [CommRing R] (n : ℕ)

theorem schur_oneBox : schur (Fin n) R oneBox=psum (Fin n) R 1 := by
  have hh : oneBox.colLen 0=1 := by
    rw [← YoungDiagram.rowLen_transpose]
    simp [oneBox,StaircaseYoungDiagramsR2.staircase_rowLen]
  unfold schur
  rw [hh,jacobiTrudi_single]
  have hr : oneBox.rowLen 0=1 := by simp [oneBox]
  change hsymm (Fin n) R (oneBox.rowLen 0)=psum (Fin n) R 1
  rw [hr]
  simp [hsymm_one,psum_one]

theorem schur_bottom : schur (Fin n) R ⊥=1 := by
  have hh : (⊥ : YoungDiagram).colLen 0=0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    exact YoungDiagram.notMem_bot (0,0) (YoungDiagram.mem_iff_lt_colLen.mpr h)
  unfold schur
  rw [hh]
  exact jacobiTrudi_empty _ _ _

theorem oneBox_transpose : oneBox.transpose=oneBox :=
  StaircaseYoungDiagramsR2.staircase_transpose 1

def localOutside (o : Orbits f) : MvPolynomial (Fin n) R :=
  ∏q : {q : Orbits (f^2) // fold f q=o},
    expand (relativeDegree f q.val) (schur (Fin n) R
      (descend (f^2) (outside P Λ) (outside_square_invariant P Λ f hP) q.val).transpose)

theorem localOutside_unmarked (o : Orbits f) (hm : descend f P hP o≠Λ) :
    localOutside f P hP Λ R n o=1 := by
  unfold localOutside
  apply Finset.prod_eq_one
  intro q _
  rw [outside_descend_fold f P hP Λ q.val,q.property,if_neg hm]
  have hbot : (⊥ : YoungDiagram).transpose=⊥ := by ext x; simp
  simp only [hbot,schur_bottom,map_one]

theorem localOutside_odd (o : Orbits f) (hm : descend f P hP o=Λ)
    (ho : Odd (orbitDegree f o)) :
    localOutside f P hP Λ R n o=psum (Fin n) R 2 := by
  unfold localOutside
  have he (q : {q : Orbits (f^2) // fold f q=o}) :
      expand (relativeDegree f q.val) (schur (Fin n) R
        (descend (f^2) (outside P Λ) (outside_square_invariant P Λ f hP) q.val).transpose)=
        psum (Fin n) R 2 := by
    rw [outside_descend_fold f P hP Λ q.val,q.property,if_pos hm,oneBox_transpose,schur_oneBox,
      relativeDegree_odd f q.val (q.property.symm ▸ ho)]
    simpa using FiniteSignedAdamsSchurR6.expand_psum (Fin n) R 2 1
  simp_rw [he]
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    odd_fiber_card f o ho,pow_one]

theorem localOutside_even (o : Orbits f) (hm : descend f P hP o=Λ)
    (heven : Even (orbitDegree f o)) :
    localOutside f P hP Λ R n o=(psum (Fin n) R 1)^2 := by
  unfold localOutside
  have he (q : {q : Orbits (f^2) // fold f q=o}) :
      expand (relativeDegree f q.val) (schur (Fin n) R
        (descend (f^2) (outside P Λ) (outside_square_invariant P Λ f hP) q.val).transpose)=
        psum (Fin n) R 1 := by
    rw [outside_descend_fold f P hP Λ q.val,q.property,if_pos hm,oneBox_transpose,schur_oneBox,
      relativeDegree_even f q.val (q.property.symm ▸ heven)]
    simpa using FiniteSignedAdamsSchurR6.expand_psum (Fin n) R 1 1
  simp_rw [he]
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    even_fiber_card f o heven]

theorem localOutside_eq (o : Orbits f) :
    localOutside f P hP Λ R n o=
      if descend f P hP o=Λ then
        if Odd (orbitDegree f o) then psum (Fin n) R 2 else (psum (Fin n) R 1)^2
      else 1 := by
  split_ifs with hm ho
  · exact localOutside_odd f P hP Λ R n o hm ho
  · exact localOutside_even f P hP Λ R n o hm (Nat.not_odd_iff_even.mp ho)
  · exact localOutside_unmarked f P hP Λ R n o hm

end Feit.MarkedSquareOrbitPolynomialR6
