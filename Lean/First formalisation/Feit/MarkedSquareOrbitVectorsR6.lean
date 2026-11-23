import Feit.MarkedSquareOrbitTensorR6
import Feit.MultialphabetSchurBasisR6
import Feit.FiniteNewtonSymmetricVectorsR6

/-! Place the literal marked square-orbit fold in the genuine weighted
separately symmetric space. Its degree pattern is the actual original
partition cardinality at each orbit. Both local membership and the full
polynomial equality are proved from a literal removable domino. No branching
rule or character comparison is used. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedSquareOrbitVectorsR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open YoungDiagramRemovableDominoR6 PartitionShapeEquivalenceR3
open FiniteJacobiTrudiR3 FiniteHomogeneousSymmetricR3 MvPolynomial

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)

def rank : ℕ := ∑o : Orbits f, orbitDegree f o*(descend f P hP o).card

theorem degree_le_rank (o : Orbits f) : (descend f P hP o).card≤rank f P hP := by
  calc
    (descend f P hP o).card = 1*(descend f P hP o).card := by simp
    _ ≤ orbitDegree f o*(descend f P hP o).card :=
      Nat.mul_le_mul_right _ (orbitDegree_pos f o)
    _ ≤ rank f P hP := by
      unfold rank
      exact Finset.single_le_sum (f := fun i : Orbits f =>
        orbitDegree f i*(descend f P hP i).card)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ o)

def pattern : MultialphabetExponentCoordinatesR3.Patterns (orbitDegree f) (rank f P hP) :=
  ⟨fun o => ⟨(descend f P hP o).card,Nat.lt_succ_of_le (degree_le_rank f P hP o)⟩,rfl⟩

variable (Λ μ : YoungDiagram) (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)

def localPolynomial (o : Orbits f) : MvPolynomial (Fin n) R :=
  if descend f P hP o=Λ then
    (if Odd (orbitDegree f o) then psum (Fin n) R 2 else (psum (Fin n) R 1)^2) *
      schur (Fin n) R μ.transpose
  else schur (Fin n) R (descend f P hP o).transpose

theorem schur_homogeneous (ν : YoungDiagram) :
    (schur (Fin n) R ν).IsHomogeneous ν.card := by
  have hh := FiniteSchurHomogeneityR3.jacobiTrudi_homogeneous (Fin n) R
    (PartitionJordanStringsR3.lengths ν)
  rw [PartitionJordanStringsR3.sum_lengths] at hh
  exact hh

theorem local_homogeneous (hdom : RemovableDomino Λ μ) (o : Orbits f) :
    (localPolynomial f P hP Λ μ R n o).IsHomogeneous (descend f P hP o).card := by
  unfold localPolynomial
  split_ifs with hm ho
  · have hh := (FiniteNewtonSymmetricVectorsR6.psum_homogeneous R n 2).mul
      (schur_homogeneous R n μ.transpose)
    simpa only [card_transpose,Nat.add_comm,hdom.card_add_two,hm] using hh
  · have hh := ((FiniteNewtonSymmetricVectorsR6.psum_homogeneous R n 1).mul
      (FiniteNewtonSymmetricVectorsR6.psum_homogeneous R n 1)).mul
      (schur_homogeneous R n μ.transpose)
    simpa only [← pow_two,card_transpose,Nat.add_comm,hdom.card_add_two,hm] using hh
  · simpa only [card_transpose] using schur_homogeneous R n (descend f P hP o).transpose

theorem local_symmetric (o : Orbits f) :
    (localPolynomial f P hP Λ μ R n o).IsSymmetric := by
  unfold localPolynomial
  split_ifs
  · exact (psum_isSymmetric (Fin n) R 2).mul (schur_isSymmetric (Fin n) R μ.transpose)
  · simpa only [pow_two] using ((psum_isSymmetric (Fin n) R 1).mul
      (psum_isSymmetric (Fin n) R 1)).mul (schur_isSymmetric (Fin n) R μ.transpose)
  · exact schur_isSymmetric (Fin n) R _

def localVector (hdom : RemovableDomino Λ μ) (o : Orbits f) :
    FiniteHomogeneousSymmetricR3.space R n (descend f P hP o).card :=
  ⟨localPolynomial f P hP Λ μ R n o,
    local_homogeneous f P hP Λ μ R n hdom o,local_symmetric f P hP Λ μ R n o⟩

def vector (hdom : RemovableDomino Λ μ) :
    MultialphabetSymmetricCoordinatesR3.space R (orbitDegree f) n (rank f P hP) :=
  MultialphabetSymmetricProductR3.vector R (orbitDegree f) n (rank f P hP)
    (pattern f P hP) (localVector f P hP Λ μ R n hdom)

theorem vector_val (hdom : RemovableDomino Λ μ) :
    (vector f P hP Λ μ R n hdom).val =
      MarkedSquareOrbitTensorR6.foldedProduct f P hP Λ μ R n := by
  rw [vector,MultialphabetSymmetricProductR3.vector_val,MarkedSquareOrbitTensorR6.foldedProduct_eq]
  rfl

def targetIndex (hn : rank f P hP≤n) :
    MultialphabetSchurBasisR6.Index (orbitDegree f) n (rank f P hP) :=
  ⟨pattern f P hP,fun o =>
    (allEquiv n (descend f P hP o).card ((degree_le_rank f P hP o).trans hn)).symm
      ⟨(descend f P hP o).transpose,card_transpose _⟩⟩

end Feit.MarkedSquareOrbitVectorsR6
