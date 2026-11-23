import Feit.FinitePointPartitionInjectionR6
import Feit.SquareOrbitPolynomialR6

/-! Literal orbit injection induced by an injective equivariant map of
finite permutation sets. Periods, square folds and relative Adams degrees
are preserved; descended point partitions extend by zero. -/

noncomputable section
open scoped Classical
namespace Feit.FinitePermutationOrbitInjectionR6
open Function BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6

variable {X Y : Type*} [Finite X] [Finite Y]
  (f : Equiv.Perm X) (g : Equiv.Perm Y) (j : X → Y)
  (hj : Injective j) (hs : Semiconj j f g)

include hs in
theorem power (k : ℕ) (x : X) : j ((f^k) x)=(g^k) (j x) := by
  simpa only [Equiv.Perm.coe_pow] using hs.iterate_right k x

include hj hs in
theorem sameCycle_iff (x y : X) : g.SameCycle (j x) (j y) ↔ f.SameCycle x y := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    refine ⟨(k:ℤ),?_⟩
    rw [zpow_natCast]
    exact hj ((power f g j hs k x).trans hk)
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    refine ⟨(k:ℤ),?_⟩
    rw [zpow_natCast]
    exact (power f g j hs k x).symm.trans (congrArg j hk)

def orbitMap : Orbits f → Orbits g :=
  Quotient.map j (fun x y h => (sameCycle_iff f g j hj hs x y).mpr h)

@[simp] theorem orbitMap_mk (x : X) :
    orbitMap f g j hj hs (Quotient.mk _ x)=Quotient.mk _ (j x) := rfl

theorem orbitMap_injective : Injective (orbitMap f g j hj hs) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      intro he
      exact Quotient.sound ((sameCycle_iff f g j hj hs x y).mp (Quotient.exact he))

include hj hs in
theorem minimalPeriod_map (x : X) : minimalPeriod g (j x)=minimalPeriod f x := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  change g^[k] (j x)=j x ↔ f^[k] x=x
  rw [← hs.iterate_right k x]
  exact hj.eq_iff

theorem orbitDegree_map (o : Orbits f) :
    orbitDegree g (orbitMap f g j hj hs o)=orbitDegree f o := by
  induction o using Quotient.inductionOn with
  | h x => exact minimalPeriod_map f g j hj hs x

include hs in
theorem square_semiconj : Semiconj j (fun x => (f^2) x) (fun y => (g^2) y) := power f g j hs 2

theorem fold_map (q : Orbits (f^2)) :
    PermutationSquareOrbitsR6.fold g
      (orbitMap (f^2) (g^2) j hj (square_semiconj f g j hs) q) =
    orbitMap f g j hj hs (PermutationSquareOrbitsR6.fold f q) := by
  induction q using Quotient.inductionOn with
  | h x => rfl

theorem relativeDegree_map (q : Orbits (f^2)) :
    MarkedSquareOrbitPolynomialR6.relativeDegree g
      (orbitMap (f^2) (g^2) j hj (square_semiconj f g j hs) q) =
    MarkedSquareOrbitPolynomialR6.relativeDegree f q := by
  unfold MarkedSquareOrbitPolynomialR6.relativeDegree
  rw [fold_map f g j hj hs q,
    orbitDegree_map (f^2) (g^2) j hj (square_semiconj f g j hs) q,
    orbitDegree_map f g j hj hs (PermutationSquareOrbitsR6.fold f q)]

variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)

theorem descend_push_at (o : Orbits f) :
    descend g (FinitePointPartitionInjectionR6.push j P)
      (FinitePointPartitionInjectionR6.push_invariant j hj P f g hs hP)
      (orbitMap f g j hj hs o) = descend f P hP o := by
  induction o using Quotient.inductionOn with
  | h x => exact FinitePointPartitionInjectionR6.push_apply j hj P x

theorem descend_push_outside (o : Orbits g) (ho : o∉Set.range (orbitMap f g j hj hs)) :
    descend g (FinitePointPartitionInjectionR6.push j P)
      (FinitePointPartitionInjectionR6.push_invariant j hj P f g hs hP) o=⊥ := by
  induction o using Quotient.inductionOn with
  | h y =>
    have hy : y∉Set.range j := by
      rintro ⟨x,rfl⟩
      exact ho ⟨Quotient.mk _ x,rfl⟩
    exact FinitePointPartitionInjectionR6.push_of_not_mem_range j P y hy

end Feit.FinitePermutationOrbitInjectionR6
