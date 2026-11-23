import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Finite.Lattice

/-! The genuine bounded-degree orbit universe of a permutation with finite
positive-period fixed sets. Degrees are actual minimal periods on SameCycle
classes. No orbit labels, cardinalities or representative models are supplied
as data. This separates the finite orbit construction from the later concrete
Frobenius power equations and from matrix primary-partition labels. -/

noncomputable section
namespace Feit.BoundedPermutationOrbitsR3
open Function

variable {X : Type*} (φ : Equiv.Perm X)

theorem minimalPeriod_sameCycle (x y : X) (h : φ.SameCycle x y) :
    minimalPeriod φ x = minimalPeriod φ y := by
  obtain ⟨z, rfl⟩ := h
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro m
  simp only [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow]
  have hc : Commute (φ ^ m) (φ ^ z) := ((Commute.refl φ).pow_left m).zpow_right z
  rw [← Equiv.Perm.mul_apply, hc.eq, Equiv.Perm.mul_apply, (φ ^ z).injective.eq_iff]

abbrev Orbits := Quotient (Equiv.Perm.SameCycle.setoid φ)

/-- The genuine minimal-period degree of a scalar orbit. Nonperiodic orbits
have degree zero and are excluded from the bounded universe below. -/
def orbitDegree : Orbits φ → ℕ :=
  Quotient.lift (minimalPeriod φ) (fun x y h => minimalPeriod_sameCycle φ x y h)

@[simp] theorem orbitDegree_mk (x : X) : orbitDegree φ (Quotient.mk _ x) = minimalPeriod φ x := rfl

def BoundedPoints (n : ℕ) := {x : X // 0 < minimalPeriod φ x ∧ minimalPeriod φ x ≤ n}

def BoundedOrbits (n : ℕ) := {o : Orbits φ // 0 < orbitDegree φ o ∧ orbitDegree φ o ≤ n}

def pointOrbit (n : ℕ) (x : BoundedPoints φ n) : BoundedOrbits φ n :=
  ⟨Quotient.mk _ x.val, x.property⟩

theorem pointOrbit_surjective (n : ℕ) : Function.Surjective (pointOrbit φ n) := by
  intro o
  obtain ⟨x, hx⟩ := Quotient.exists_rep o.val
  have hp : 0 < minimalPeriod φ x ∧ minimalPeriod φ x ≤ n := by
    simpa only [← hx, orbitDegree_mk] using o.property
  exact ⟨⟨x, hp⟩, Subtype.ext hx⟩

/-- The bound contains only finitely many points because it is contained in
the union of the actual positive-period fixed sets for periods 1,...,n. -/
theorem finite_boundedPoints (n : ℕ)
    (hfinite : ∀ r : ℕ, 0 < r → Set.Finite {x : X | IsPeriodicPt φ r x}) :
    Finite (BoundedPoints φ n) := by
  have hU : Set.Finite (⋃ r : Fin n, {x : X | IsPeriodicPt φ (r.val + 1) x}) :=
    Set.finite_iUnion fun r => hfinite (r.val + 1) (by omega)
  have hB : Set.Finite {x : X | 0 < minimalPeriod φ x ∧ minimalPeriod φ x ≤ n} := by
    apply hU.subset
    intro x hx
    change 0 < minimalPeriod φ x ∧ minimalPeriod φ x ≤ n at hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨minimalPeriod φ x - 1, by omega⟩, ?_⟩
    change IsPeriodicPt φ (minimalPeriod φ x - 1 + 1) x
    have he : minimalPeriod φ x - 1 + 1 = minimalPeriod φ x := by omega
    simpa only [he] using isPeriodicPt_minimalPeriod φ x
  exact hB.to_subtype

theorem finite_boundedOrbits (n : ℕ)
    (hfinite : ∀ r : ℕ, 0 < r → Set.Finite {x : X | IsPeriodicPt φ r x}) :
    Finite (BoundedOrbits φ n) := by
  let : Finite (BoundedPoints φ n) := finite_boundedPoints φ n hfinite
  exact Finite.of_surjective (pointOrbit φ n) (pointOrbit_surjective φ n)

def degree {n : ℕ} (o : BoundedOrbits φ n) : ℕ := orbitDegree φ o.val

theorem degree_pos {n : ℕ} (o : BoundedOrbits φ n) : 0 < degree φ o := o.property.1

theorem degree_le {n : ℕ} (o : BoundedOrbits φ n) : degree φ o ≤ n := o.property.2

/-- The reference's divisibility restriction is exactly the fixed-point
condition on each actual scalar representative. -/
theorem periodic_iff_degree_dvd (n r : ℕ) (x : BoundedPoints φ n) :
    IsPeriodicPt φ r x.val ↔ degree φ (pointOrbit φ n x) ∣ r :=
  isPeriodicPt_iff_minimalPeriod_dvd

def representative {n : ℕ} (o : BoundedOrbits φ n) : X := Quotient.out o.val

theorem representative_degree {n : ℕ} (o : BoundedOrbits φ n) :
    minimalPeriod φ (representative φ o) = degree φ o := by
  change orbitDegree φ (Quotient.mk _ (Quotient.out o.val)) = orbitDegree φ o.val
  rw [Quotient.out_eq]

theorem representative_periodic_iff {n : ℕ} (o : BoundedOrbits φ n) (r : ℕ) :
    IsPeriodicPt φ r (representative φ o) ↔ degree φ o ∣ r := by
  rw [isPeriodicPt_iff_minimalPeriod_dvd, representative_degree]

end Feit.BoundedPermutationOrbitsR3
