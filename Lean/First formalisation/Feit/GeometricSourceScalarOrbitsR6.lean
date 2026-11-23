import Feit.ActualSourceScalarLabelsR5

/-! The finite-level scalar orbit universe used by the fixed-psi labels is
literally the full bounded-degree scalar orbit universe. Inclusion of the
factorial fixed torus into the ambient unit group induces an equivalence:
every positive period at most n divides n!, and no two ambient cycles are
identified by restriction to the fixed torus. Representatives and degrees
are preserved. This supplies the finite-level/ambient-scalar comparison
needed for source semisimple support. It does not classify semisimple
matrix classes or assert a geometric character correspondence. -/

noncomputable section
namespace Feit.GeometricSourceScalarOrbitsR6
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3

section Generic
variable {T : Type*} [Group T] (φ : MulAut T) (d : ℕ)

theorem torus_minimalPeriod (x : fixedTorus φ d) :
    minimalPeriod (torusAutomorphism φ d).toEquiv x = minimalPeriod φ.toEquiv x.val := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro r
  constructor
  · intro h
    exact (torusAutomorphism_iterate_val φ d r x).symm.trans (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((torusAutomorphism_iterate_val φ d r x).trans h)

theorem torus_zpow_val (z : ℤ) (x : fixedTorus φ d) :
    (((torusAutomorphism φ d).toEquiv ^ z) x).val = (φ.toEquiv ^ z) x.val := by
  induction z using Int.induction_on with
  | zero => rfl
  | succ z ih =>
    rw [add_comm (z : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    change φ (((torusAutomorphism φ d).toEquiv ^ (z : ℤ)) x).val = _
    rw [ih, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rfl
  | pred z ih =>
    rw [sub_eq_add_neg, add_comm (-(z : ℤ)) (-1), zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    change φ.symm (((torusAutomorphism φ d).toEquiv ^ (-(z : ℤ))) x).val = _
    rw [ih]
    rw [zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rfl

theorem sameCycle_iff (x y : fixedTorus φ d) :
    Equiv.Perm.SameCycle (torusAutomorphism φ d).toEquiv x y ↔
      Equiv.Perm.SameCycle φ.toEquiv x.val y.val := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (torus_zpow_val φ d z x).symm.trans (congrArg Subtype.val hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext ((torus_zpow_val φ d z x).trans hz)⟩

def orbitMap : Orbits (torusAutomorphism φ d).toEquiv → Orbits φ.toEquiv :=
  Quotient.lift (fun x : fixedTorus φ d => Quotient.mk _ x.val)
    (fun x y hxy => Quotient.sound ((sameCycle_iff φ d x y).mp hxy))

@[simp] theorem orbitMap_mk (x : fixedTorus φ d) :
    orbitMap φ d (Quotient.mk _ x) = Quotient.mk _ x.val := rfl

theorem orbitMap_injective : Function.Injective (orbitMap φ d) := by
  intro o q
  induction o using Quotient.inductionOn with
  | h x =>
    induction q using Quotient.inductionOn with
    | h y =>
      intro he
      exact Quotient.sound ((sameCycle_iff φ d x y).mpr (Quotient.exact he))

theorem orbitMap_degree (o : Orbits (torusAutomorphism φ d).toEquiv) :
    orbitDegree φ.toEquiv (orbitMap φ d o) =
      orbitDegree (torusAutomorphism φ d).toEquiv o := by
  induction o using Quotient.inductionOn with
  | h x => exact (torus_minimalPeriod φ d x).symm

def boundedMap (n : ℕ) (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    BoundedOrbits φ.toEquiv n :=
  ⟨orbitMap φ d o.val, by simpa only [orbitMap_degree] using o.property⟩

theorem boundedMap_injective (n : ℕ) : Function.Injective (boundedMap φ d n) := by
  intro o q he
  exact Subtype.ext (orbitMap_injective φ d (congrArg Subtype.val he))

theorem boundedMap_degree (n : ℕ)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    degree φ.toEquiv (boundedMap φ d n o) =
      degree (torusAutomorphism φ d).toEquiv o := orbitMap_degree φ d o.val

theorem boundedMap_factorial_surjective (n : ℕ) :
    Function.Surjective (boundedMap φ (commonLevel n) n) := by
  intro o
  let x : fixedTorus φ (commonLevel n) :=
    ⟨representative φ.toEquiv o, (representative_periodic_iff φ.toEquiv o _).mpr
      (Nat.dvd_factorial o.property.1 o.property.2)⟩
  have hx : minimalPeriod (torusAutomorphism φ (commonLevel n)).toEquiv x =
      degree φ.toEquiv o :=
    (torus_minimalPeriod φ (commonLevel n) x).trans (representative_degree φ.toEquiv o)
  refine ⟨⟨Quotient.mk _ x, by
    simpa only [orbitDegree_mk, hx, BoundedPermutationOrbitsR3.degree] using o.property⟩, ?_⟩
  apply Subtype.ext
  exact Quotient.out_eq o.val

def boundedEquiv (n : ℕ) :
    BoundedOrbits (torusAutomorphism φ (commonLevel n)).toEquiv n ≃
      BoundedOrbits φ.toEquiv n :=
  Equiv.ofBijective (boundedMap φ (commonLevel n) n)
    ⟨boundedMap_injective φ (commonLevel n) n, boundedMap_factorial_surjective φ n⟩

theorem boundedEquiv_degree (n : ℕ)
    (o : BoundedOrbits (torusAutomorphism φ (commonLevel n)).toEquiv n) :
    degree φ.toEquiv (boundedEquiv φ n o) =
      degree (torusAutomorphism φ (commonLevel n)).toEquiv o :=
  boundedMap_degree φ (commonLevel n) n o

theorem boundedEquiv_val (n : ℕ)
    (o : BoundedOrbits (torusAutomorphism φ (commonLevel n)).toEquiv n) :
    (boundedEquiv φ n o).val = orbitMap φ (commonLevel n) o.val := rfl

end Generic
end Feit.GeometricSourceScalarOrbitsR6
