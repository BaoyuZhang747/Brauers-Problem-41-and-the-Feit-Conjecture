import Feit.FiniteTorusCharacterFourierR3
import Feit.DivisorTorusPairingR4

/-! Multiplication by a fixed degree-one scalar acts on the literal scalar
Frobenius orbits, preserving every period. Inverse translation of the actual
orbit alphabets makes the finite Fourier polynomial an eigenvector, with
the scalar derived by reindexing the finite torus sum. -/

noncomputable section
open scoped BigOperators
namespace Feit.ScalarOrbitTranslationR6
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3

variable {T : Type*} [CommGroup T] (φ : MulAut T)

theorem fixed_one (c : fixedTorus φ 1) : φ c.val = c.val := by
  have hc : IsPeriodicPt φ 1 c.val := c.property
  simpa only [IsPeriodicPt, IsFixedPt, iterate_one] using hc

theorem translate_iterate (c : fixedTorus φ 1) (k : ℕ) (x : T) :
    φ^[k] (c.val * x) = c.val * φ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, map_mul, fixed_one, iterate_succ_apply']

def translation (c : fixedTorus φ 1) : Equiv.Perm T := Equiv.mulLeft c.val

theorem translation_conjugate (c : fixedTorus φ 1) :
    translation φ c * φ.toEquiv * (translation φ c)⁻¹ = φ.toEquiv := by
  ext x
  change c.val * φ (c.val⁻¹ * x) = φ x
  rw [map_mul, map_inv, fixed_one, mul_inv_cancel_left]

theorem translate_sameCycle (c : fixedTorus φ 1) {x y : T}
    (h : Equiv.Perm.SameCycle φ.toEquiv x y) :
    Equiv.Perm.SameCycle φ.toEquiv (c.val * x) (c.val * y) := by
  have he := h.conj (g := translation φ c)
  rw [translation_conjugate] at he
  exact he

theorem translate_minimalPeriod (c : fixedTorus φ 1) (x : T) :
    minimalPeriod φ (c.val*x) = minimalPeriod φ x := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  change (φ^[k] (c.val*x) = c.val*x) ↔ φ^[k] x = x
  rw [translate_iterate, mul_left_cancel_iff]

def orbitMap (c : fixedTorus φ 1) : Orbits φ.toEquiv → Orbits φ.toEquiv :=
  Quotient.map (fun x => c.val*x) (fun _ _ h => translate_sameCycle φ c h)

@[simp] theorem orbitMap_mk (c : fixedTorus φ 1) (x : T) :
    orbitMap φ c (Quotient.mk _ x) = Quotient.mk _ (c.val*x) := rfl

theorem orbitMap_degree (c : fixedTorus φ 1) (o : Orbits φ.toEquiv) :
    orbitDegree φ.toEquiv (orbitMap φ c o) = orbitDegree φ.toEquiv o := by
  induction o using Quotient.inductionOn with
  | h x => exact translate_minimalPeriod φ c x

def orbitEquiv (c : fixedTorus φ 1) : Equiv.Perm (Orbits φ.toEquiv) where
  toFun := orbitMap φ c
  invFun := orbitMap φ c⁻¹
  left_inv o := by
    induction o using Quotient.inductionOn with
    | h x => simp only [orbitMap_mk, Subgroup.coe_inv, inv_mul_cancel_left]
  right_inv o := by
    induction o using Quotient.inductionOn with
    | h x => simp only [orbitMap_mk, Subgroup.coe_inv, mul_inv_cancel_left]

def boundedEquiv (n : ℕ) (c : fixedTorus φ 1) :
    Equiv.Perm (BoundedOrbits φ.toEquiv n) :=
  (orbitEquiv φ c).subtypeEquiv (by
    intro o
    change (0 < orbitDegree φ.toEquiv o ∧ orbitDegree φ.toEquiv o ≤ n) ↔
      (0 < orbitDegree φ.toEquiv (orbitMap φ c o) ∧
        orbitDegree φ.toEquiv (orbitMap φ c o) ≤ n)
    rw [orbitMap_degree])

theorem boundedEquiv_degree (n : ℕ) (c : fixedTorus φ 1)
    (o : BoundedOrbits φ.toEquiv n) :
    degree φ.toEquiv (boundedEquiv φ n c o) = degree φ.toEquiv o :=
  orbitMap_degree φ c o.val

@[simp] theorem boundedEquiv_inverse (n : ℕ) (c : fixedTorus φ 1)
    (o : BoundedOrbits φ.toEquiv n) :
    boundedEquiv φ n c⁻¹ (boundedEquiv φ n c o) = o :=
  (boundedEquiv φ n c).left_inv o

theorem scalarOrbit_mul (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (c : fixedTorus φ 1) (x : fixedTorus φ r) :
    scalarOrbit φ n r hr hrn (DivisorTorusPairingR4.inclusion φ 1 r (one_dvd r) c * x) =
      boundedEquiv φ n c (scalarOrbit φ n r hr hrn x) := by
  apply Subtype.ext
  rfl

variable {R : Type*} [CommRing R]

/-- Inverse scalar translation on the outer alphabets; within each alphabet
the variables are retained literally. -/
def alphabetMap (n : ℕ) (c : fixedTorus φ 1) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R →ₐ[R]
      MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R :=
  MvPolynomial.rename (fun v => (boundedEquiv φ n c⁻¹ v.1, v.2))

theorem alphabetMap_orbitPower (n : ℕ) (c : fixedTorus φ 1)
    (o : BoundedOrbits φ.toEquiv n) (k : ℕ) :
    alphabetMap φ n c (orbitPower (R := R) φ n o k) =
      orbitPower φ n (boundedEquiv φ n c⁻¹ o) k := by
  simp only [alphabetMap, orbitPower, map_sum, map_pow, MvPolynomial.rename_X]

theorem alphabetMap_fourierPower (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    [Fintype (fixedTorus φ r)] (c : fixedTorus φ 1)
    (ξ : fixedTorus φ r →* Rˣ) :
    alphabetMap φ n c (fourierPower φ n r hr hrn ξ) =
      (ξ (DivisorTorusPairingR4.inclusion φ 1 r (one_dvd r) c) : R) •
        fourierPower φ n r hr hrn ξ := by
  classical
  let z := DivisorTorusPairingR4.inclusion φ 1 r (one_dvd r) c
  unfold fourierPower
  rw [map_smul, map_sum]
  simp only [map_smul, alphabetMap_orbitPower]
  rw [← Equiv.sum_comp (Equiv.mulLeft z)]
  change (-1 : R) ^ (r-1) • (∑ x : fixedTorus φ r,
    (ξ (z*x) : R) • orbitPower φ n
      (boundedEquiv φ n c⁻¹ (scalarOrbit φ n r hr hrn (z*x)))
      (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn (z*x)))) = _
  simp_rw [show ∀ x : fixedTorus φ r, scalarOrbit φ n r hr hrn (z*x) =
    boundedEquiv φ n c (scalarOrbit φ n r hr hrn x) from fun x =>
      scalarOrbit_mul φ n r hr hrn c x]
  simp only [boundedEquiv_inverse, boundedEquiv_degree, map_mul, Units.val_mul,
    mul_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

end Feit.ScalarOrbitTranslationR6
