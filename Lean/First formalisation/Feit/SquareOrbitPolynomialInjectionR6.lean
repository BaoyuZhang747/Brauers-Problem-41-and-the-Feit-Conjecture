import Feit.FinitePermutationOrbitInjectionR6

/-! Zero extension of the actual lower point partitions across an equivariant
finite injection only renames the supported alphabets of the literal fold.
All new square-orbit factors are proved to be one. No coefficient comparison
or Harish--Chandra premise is used. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SquareOrbitPolynomialInjectionR6
open MvPolynomial Function BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open FinitePermutationOrbitInjectionR6 SquareOrbitPolynomialR6

variable {X Y : Type*} [Finite X] [Finite Y]
  (f : Equiv.Perm X) (g : Equiv.Perm Y) (j : X → Y)
  (hj : Injective j) (hs : Semiconj j f g)
local instance oldPointFintype : Fintype X := Fintype.ofFinite _
local instance newPointFintype : Fintype Y := Fintype.ofFinite _
local instance oldOrbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance newOrbitFintype : Fintype (Orbits g) := Fintype.ofFinite _
local instance oldSquareFintype : Fintype (Orbits (f^2)) := Fintype.ofFinite _
local instance newSquareFintype : Fintype (Orbits (g^2)) := Fintype.ofFinite _

variable (P : X → YoungDiagram) (hP : ∀x,P ((f^2) x)=P x)

local notation "Pnew" => FinitePointPartitionInjectionR6.push j P
local notation "hPnew" => FinitePointPartitionInjectionR6.push_invariant j hj P (f^2) (g^2)
  (square_semiconj f g j hs) hP

theorem lowerRank_push : lowerRank g (descend (g^2) Pnew hPnew)=
    lowerRank f (descend (f^2) P hP) := by
  unfold lowerRank
  rw [descend_weighted_sum,descend_weighted_sum,
    FinitePointPartitionInjectionR6.push_sum j hj P]

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)

theorem polynomial_push : polynomial g (descend (g^2) Pnew hPnew) R n =
    rename (fun z : Orbits f × Fin n => (orbitMap f g j hj hs z.1,z.2))
      (polynomial f (descend (f^2) P hP) R n) := by
  unfold polynomial
  rw [map_prod]
  symm
  apply Fintype.prod_of_injective
    (orbitMap (f^2) (g^2) j hj (square_semiconj f g j hs))
    (orbitMap_injective (f^2) (g^2) j hj (square_semiconj f g j hs))
  · intro q hq
    rw [descend_push_outside (f^2) (g^2) j hj (square_semiconj f g j hs) P hP q hq]
    simp only [show (⊥:YoungDiagram).transpose=⊥ from rfl,
      MarkedSquareOrbitPolynomialR6.schur_bottom,map_one]
  · intro q
    rw [descend_push_at (f^2) (g^2) j hj (square_semiconj f g j hs) P hP q,
      relativeDegree_map f g j hj hs q,fold_map f g j hj hs q,rename_rename]
    rfl

end Feit.SquareOrbitPolynomialInjectionR6
