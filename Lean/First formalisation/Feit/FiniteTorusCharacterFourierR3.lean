import Feit.BoundedOrbitFixedPointSumR3
import Feit.FiniteGreenAlphabetR3
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The finite torus-character part of Green/Thiem--Vinroot (4.4).
The torus is the actual fixed subgroup of a genuine automorphism. A genuine
unit-valued character supplies each coefficient. Grouping uses the SUM of
its values on each scalar orbit, without assuming those values are constant.
Forward Frobenius pullback and coefficient-ring maps preserve the stated
finite Fourier expression. The dual direct limit, norm compatibility and
full character comparison remain separate; no published input is added.

Reference: Thiem--Vinroot (2007), Section 2, printed709--710, and Section4.1
Eq.(4.4), printed715/PDF9. The sign here uses the total torus exponent r;
the reference substitutes r=n*|phi| for a dual orbit phi. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusCharacterFourierR3
open Function BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3

variable {T : Type*} [Group T] (φ : MulAut T)

theorem aut_pow_apply (r : ℕ) (x : T) : (φ ^ r) x = φ^[r] x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, MulAut.mul_apply, ih, Function.iterate_succ_apply]

/-- The actual fixed subgroup T_r; no list of torus elements is supplied. -/
def fixedTorus (r : ℕ) : Subgroup T where
  carrier := {x | IsPeriodicPt φ r x}
  one_mem' := by
    change φ^[r] 1 = 1
    rw [← aut_pow_apply]
    exact map_one _
  mul_mem' := by
    intro x y hx hy
    change φ^[r] (x*y) = x*y
    rw [← aut_pow_apply, map_mul, aut_pow_apply, aut_pow_apply, hx, hy]
  inv_mem' := by
    intro x hx
    change φ^[r] x⁻¹ = x⁻¹
    rw [← aut_pow_apply, map_inv, aut_pow_apply, hx]

@[simp] theorem mem_fixedTorus (r : ℕ) (x : T) :
    x ∈ fixedTorus φ r ↔ IsPeriodicPt φ r x := Iff.rfl

/-- Frobenius restricted to its genuine finite-period fixed subgroup. -/
def torusAutomorphism (r : ℕ) : MulAut (fixedTorus φ r) where
  toFun x := ⟨φ x, x.property.apply⟩
  invFun x := ⟨φ.symm x, by
    change φ^[r] (φ.symm x.val) = φ.symm x.val
    apply φ.injective
    rw [← Function.iterate_succ_apply' φ r (φ.symm x.val), Function.iterate_succ_apply,
      φ.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x)
  right_inv x := Subtype.ext (φ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (φ.map_mul x y)

@[simp] theorem torusAutomorphism_val (r : ℕ) (x : fixedTorus φ r) :
    (torusAutomorphism φ r x).val = φ x.val := rfl

abbrev scalarOrbit (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (x : fixedTorus φ r) : BoundedOrbits φ.toEquiv n :=
  fixedOrbit φ.toEquiv n r hr hrn x

theorem scalarOrbit_frobenius (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (x : fixedTorus φ r) :
    scalarOrbit φ n r hr hrn (torusAutomorphism φ r x) =
      scalarOrbit φ n r hr hrn x := by
  apply Subtype.ext
  exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid φ.toEquiv)
    (show Equiv.Perm.SameCycle φ.toEquiv x.val (φ x.val) from ⟨1, by simp⟩)).symm

variable (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
  [Fintype (fixedTorus φ r)] [Fintype (BoundedOrbits φ.toEquiv n)]
  {R : Type*} [CommRing R]

omit [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem character_value_pow_card (ξ : fixedTorus φ r →* Rˣ)
    (x : fixedTorus φ r) : (ξ x : R) ^ Fintype.card (fixedTorus φ r) = 1 := by
  have hx : x ^ Fintype.card (fixedTorus φ r) = 1 := pow_card_eq_one
  have hξ := congrArg (fun y : fixedTorus φ r => (ξ y : R)) hx
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using hξ

/-- The actual weighted orbit sum. In general it is not degree times a
single representative value. -/
def orbitCoefficient (ξ : fixedTorus φ r →* Rˣ)
    (o : BoundedOrbits φ.toEquiv n) : R := by
  classical
  exact ∑ x : {x : fixedTorus φ r // scalarOrbit φ n r hr hrn x = o},
    (ξ x.val : R)

omit [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem orbitCoefficient_eq_zero (ξ : fixedTorus φ r →* Rˣ)
    (o : BoundedOrbits φ.toEquiv n) (ho : ¬ degree φ.toEquiv o ∣ r) :
    orbitCoefficient φ n r hr hrn ξ o = 0 := by
  classical
  have : IsEmpty {x : fixedTorus φ r // scalarOrbit φ n r hr hrn x = o} :=
    ⟨fun x => ho (x.property ▸ fixedOrbit_degree_dvd φ.toEquiv n r hr hrn x.val)⟩
  exact Finset.sum_eq_zero fun x _ => isEmptyElim x

theorem weighted_sum_by_orbits (ξ : fixedTorus φ r →* Rˣ)
    {A : Type*} [AddCommMonoid A] [Module R A]
    (f : BoundedOrbits φ.toEquiv n → A) :
    (∑ x : fixedTorus φ r, (ξ x : R) • f (scalarOrbit φ n r hr hrn x)) =
      ∑ o, orbitCoefficient φ n r hr hrn ξ o • f o := by
  classical
  rw [← Fintype.sum_fiberwise (scalarOrbit φ n r hr hrn)]
  apply Finset.sum_congr rfl
  intro o _
  unfold orbitCoefficient
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x _
  rw [x.property]

/-- One power sum in an actual scalar-orbit alphabet over the coefficient ring. -/
def orbitPower (o : BoundedOrbits φ.toEquiv n) (k : ℕ) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R :=
  ∑ j : Fin n, MvPolynomial.X (o,j) ^ k

/-- Literal finite Fourier transform, with the total torus exponent r. -/
def fourierPower (ξ : fixedTorus φ r →* Rˣ) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R :=
  (-1 : R) ^ (r-1) • ∑ x : fixedTorus φ r,
    (ξ x : R) • orbitPower φ n (scalarOrbit φ n r hr hrn x)
      (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn x))

theorem fourierPower_grouped (ξ : fixedTorus φ r →* Rˣ) :
    fourierPower φ n r hr hrn ξ =
      (-1 : R) ^ (r-1) • ∑ o : BoundedOrbits φ.toEquiv n,
        orbitCoefficient φ n r hr hrn ξ o • orbitPower φ n o (r / degree φ.toEquiv o) := by
  unfold fourierPower
  apply congrArg (fun x => (-1 : R) ^ (r-1) • x)
  exact weighted_sum_by_orbits φ n r hr hrn ξ
    (fun o => orbitPower φ n o (r / degree φ.toEquiv o))

omit [Fintype (BoundedOrbits φ.toEquiv n)] in
/-- Forward pullback by Frobenius: xi is replaced by xi composed with F.
The equality follows from the actual permutation of T_r and its orbit labels. -/
theorem fourierPower_pullback (ξ : fixedTorus φ r →* Rˣ) :
    fourierPower φ n r hr hrn (ξ.comp (torusAutomorphism φ r).toMonoidHom) =
      fourierPower φ n r hr hrn ξ := by
  unfold fourierPower
  congr 1
  have he := Equiv.sum_comp (torusAutomorphism φ r).toEquiv
    (fun x : fixedTorus φ r => (ξ x : R) • orbitPower (R := R) φ n
      (scalarOrbit φ n r hr hrn x) (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn x)))
  change (∑ x : fixedTorus φ r, (ξ (torusAutomorphism φ r x) : R) • orbitPower φ n
      (scalarOrbit φ n r hr hrn (torusAutomorphism φ r x))
      (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn (torusAutomorphism φ r x)))) = _ at he
  simp_rw [scalarOrbit_frobenius] at he
  exact he

theorem fourierPower_one :
    fourierPower φ n r hr hrn (1 : fixedTorus φ r →* Rˣ) =
      (-1 : R) ^ (r-1) • ∑ o : BoundedOrbits φ.toEquiv n,
        if degree φ.toEquiv o ∣ r then degree φ.toEquiv o •
          orbitPower (R := R) φ n o (r / degree φ.toEquiv o) else 0 := by
  unfold fourierPower
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  apply congrArg (fun x => (-1 : R) ^ (r-1) • x)
  let : Fintype (FixedPoints φ.toEquiv r) := ‹Fintype (fixedTorus φ r)›
  exact sum_fixed_by_orbits φ.toEquiv n r hr hrn
    (fun o => orbitPower (R := R) φ n o (r / degree φ.toEquiv o))

omit [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem map_fourierPower {S : Type*} [CommRing S] (f : R →+* S)
    (ξ : fixedTorus φ r →* Rˣ) :
    MvPolynomial.map f (fourierPower φ n r hr hrn ξ) =
      fourierPower φ n r hr hrn ((Units.map f.toMonoidHom).comp ξ) := by
  have hm (a : R) (P : MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R) :
      MvPolynomial.map f (a • P) = f a • MvPolynomial.map f P := by
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      ← MvPolynomial.smul_eq_C_mul]
  simp only [fourierPower, hm, map_pow, map_neg, map_one, map_sum,
    MonoidHom.comp_apply, Units.coe_map]
  apply congrArg (fun P => (-1 : S) ^ (r-1) • P)
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun P => f (ξ x : R) • P)
  simp only [orbitPower, map_sum, map_pow, MvPolynomial.map_X]

/-- At the trivial character this recovers the already constructed rational
power transform, including its proven degree factors. -/
theorem fourierPower_one_rational :
    fourierPower φ n r hr hrn (1 : fixedTorus φ r →* ℚˣ) =
      FiniteGreenAlphabetR3.transformedPower (degree φ.toEquiv) n r := by
  classical
  rw [fourierPower_one]
  simp only [FiniteGreenAlphabetR3.transformedPower, FiniteGreenAlphabetR3.alphabetPower,
    orbitPower, Nat.cast_smul_eq_nsmul]

end Feit.FiniteTorusCharacterFourierR3
