import Feit.MarkedSquareOrbitPolynomialR6

/-! Group the literal squared-orbit outside factors in the actual upper
orbit alphabets, then multiply by the unchanged marked middle factors.
Every usual partition is transposed explicitly. The resulting expression
has p_2 at marked odd cycles, p_1 squared at marked even cycles and no
outside factor at unmarked cycles. No Schur-coordinate value is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedSquareOrbitTensorR6
open BoundedPermutationOrbitsR3 PermutationSquareOrbitsR6
open FinitePointPartitionLabelsR6 MarkedPointPartitionLabelsR6
open MarkedSquareOrbitPolynomialR6 FiniteJacobiTrudiR3 MvPolynomial

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance squareOrbitFintype : Fintype (Orbits (f^2)) := Fintype.ofFinite _
local instance fiberFintype (o : Orbits f) :
    Fintype {q : Orbits (f^2) // fold f q=o} := Fintype.ofFinite _

variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x) (Λ μ : YoungDiagram)
  (R : Type*) [CommRing R] (n : ℕ)

def outsideProduct : MvPolynomial (Orbits f × Fin n) R :=
  ∏q : Orbits (f^2), rename (fun i : Fin n => (fold f q,i))
    (expand (relativeDegree f q) (schur (Fin n) R
      (descend (f^2) (outside P Λ) (outside_square_invariant P Λ f hP) q).transpose))

theorem outsideProduct_grouped :
    outsideProduct f P hP Λ R n=
      ∏o : Orbits f, rename (fun i : Fin n => (o,i)) (localOutside f P hP Λ R n o) := by
  unfold outsideProduct
  rw [← Fintype.prod_fiberwise (fold f)]
  apply Finset.prod_congr rfl
  intro o _
  rw [localOutside,map_prod]
  rw [show (Subtype.fintype fun q : Orbits (f^2) => fold f q=o)=
    MarkedSquareOrbitPolynomialR6.fiberFintype f o from Subsingleton.elim _ _]
  apply Finset.prod_congr rfl
  intro q _
  rw [q.property]

theorem middle_descend (o : Orbits f) :
    descend f (middle P Λ μ) (middle_invariant P Λ μ f hP) o=
      if descend f P hP o=Λ then μ else descend f P hP o := by
  induction o using Quotient.inductionOn with
  | h x => rfl

def middleProduct : MvPolynomial (Orbits f × Fin n) R :=
  ∏o : Orbits f, rename (fun i : Fin n => (o,i))
    (schur (Fin n) R (descend f (middle P Λ μ) (middle_invariant P Λ μ f hP) o).transpose)

def foldedProduct : MvPolynomial (Orbits f × Fin n) R :=
  outsideProduct f P hP Λ R n * middleProduct f P hP Λ μ R n

theorem foldedProduct_factors :
    foldedProduct f P hP Λ μ R n=
      ∏o : Orbits f, rename (fun i : Fin n => (o,i))
        (localOutside f P hP Λ R n o *
          schur (Fin n) R (descend f (middle P Λ μ) (middle_invariant P Λ μ f hP) o).transpose) := by
  rw [foldedProduct,outsideProduct_grouped,middleProduct,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro o _
  exact (map_mul _ _ _).symm

theorem foldedProduct_eq :
    foldedProduct f P hP Λ μ R n=
      ∏o : Orbits f, rename (fun i : Fin n => (o,i))
        (if descend f P hP o=Λ then
          (if Odd (orbitDegree f o) then psum (Fin n) R 2 else (psum (Fin n) R 1)^2) *
            schur (Fin n) R μ.transpose
        else schur (Fin n) R (descend f P hP o).transpose) := by
  rw [foldedProduct_factors]
  apply Finset.prod_congr rfl
  intro o _
  rw [localOutside_eq,middle_descend f P hP Λ μ o]
  split_ifs <;> simp

end Feit.MarkedSquareOrbitTensorR6
