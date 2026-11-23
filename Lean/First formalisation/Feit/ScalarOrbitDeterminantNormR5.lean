import Feit.FiniteTorusDeterminantActionR5

/-! The determinant weight of a scalar Frobenius orbit is its actual
minimal-period norm to T1. This is independent of the representative. For
an element fixed at level r, its level-r norm is the minimal-orbit norm to
the power r/degree. These identities supply the scalar-alphabet action
needed for determinant twisting of the Fourier expression. -/

noncomputable section
namespace Feit.ScalarOrbitDeterminantNormR5
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteTorusNormR3 FiniteTorusNormTowerR3 ScalarTorusNormDivisorsR3

variable {T : Type*} [CommGroup T] (φ : MulAut T)

theorem normProduct_pow (r k : ℕ) (x : T) :
    normProduct φ r (x ^ k) = normProduct φ r x ^ k := by
  induction k with
  | zero => simp [normProduct]
  | succ k ih => rw [pow_succ, normProduct_mul, ih, pow_succ]

theorem normProduct_fixed_input (k : ℕ) (x : T) (hx : φ x = x) :
    normProduct φ k x = x ^ k := by
  have hp (i : ℕ) : (φ ^ i) x = x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', MulAut.mul_apply, ih, hx]
  simp only [normProduct, hp, Finset.prod_const, Finset.card_range]

theorem normProduct_repeat (d k : ℕ) (x : T) (hx : IsPeriodicPt φ d x) :
    normProduct φ (d*k) x = normProduct φ d x ^ k := by
  rw [← normProduct_tower, normProduct_fixed_input (φ ^ d) k x
    (by rw [aut_pow_apply]; exact hx), normProduct_pow]

/-- The actual norm over the minimal-period scalar orbit. -/
def pointNorm (x : T) : fixedTorus φ 1 :=
  ⟨normProduct φ (minimalPeriod φ x) x, by
    change φ^[1] _ = _
    rw [Function.iterate_one]
    apply normProduct_fixed
    rw [aut_pow_apply]
    exact isPeriodicPt_minimalPeriod φ x⟩

theorem pointNorm_frobenius (x : T) : pointNorm φ (φ x) = pointNorm φ x := by
  apply Subtype.ext
  have hd : minimalPeriod φ (φ x) = minimalPeriod φ x :=
    (minimalPeriod_sameCycle φ.toEquiv x (φ x) ⟨1, by simp⟩).symm
  change normProduct φ (minimalPeriod φ (φ x)) (φ x) = normProduct φ (minimalPeriod φ x) x
  rw [hd, normProduct_commute φ φ (Commute.refl φ)]
  apply normProduct_fixed
  rw [aut_pow_apply]
  exact isPeriodicPt_minimalPeriod φ x

theorem pointNorm_sameCycle {x y : T} (h : Equiv.Perm.SameCycle φ.toEquiv x y) :
    pointNorm φ x = pointNorm φ y :=
  FiniteTorusDualOrbitsR3.invariant_sameCycle φ.toEquiv (pointNorm φ)
    (pointNorm_frobenius φ) h

/-- Choice-free norm value on the actual scalar-orbit quotient. -/
def orbitNorm : Orbits φ.toEquiv → fixedTorus φ 1 :=
  Quotient.lift (pointNorm φ) (fun _ _ h => pointNorm_sameCycle φ h)

@[simp] theorem orbitNorm_mk (x : T) :
    orbitNorm φ (Quotient.mk _ x) = pointNorm φ x := rfl

def boundedNorm {n : ℕ} (o : BoundedOrbits φ.toEquiv n) : fixedTorus φ 1 :=
  orbitNorm φ o.val

@[simp] theorem boundedNorm_scalarOrbit (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (x : fixedTorus φ r) :
    boundedNorm φ (scalarOrbit φ n r hr hrn x) = pointNorm φ x.val := rfl

theorem normTo_one_eq_pointNorm_pow (r : ℕ) (x : fixedTorus φ r) :
    normTo φ r 1 (one_dvd r) x = pointNorm φ x.val ^ (r / minimalPeriod φ x.val) := by
  apply Subtype.ext
  change normProduct (φ ^ 1) (r/1) x.val =
    normProduct φ (minimalPeriod φ x.val) x.val ^ (r / minimalPeriod φ x.val)
  rw [pow_one, Nat.div_one]
  have hd : minimalPeriod φ x.val ∣ r := x.property.minimalPeriod_dvd
  calc
    normProduct φ r x.val =
        normProduct φ (minimalPeriod φ x.val * (r / minimalPeriod φ x.val)) x.val :=
      congrArg (fun k => normProduct φ k x.val) (Nat.mul_div_cancel' hd).symm
    _ = _ := normProduct_repeat φ _ _ x.val (isPeriodicPt_minimalPeriod φ x.val)

theorem normTo_one_eq_boundedNorm_pow (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (x : fixedTorus φ r) :
    normTo φ r 1 (one_dvd r) x =
      boundedNorm φ (scalarOrbit φ n r hr hrn x) ^
        (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn x)) :=
  normTo_one_eq_pointNorm_pow φ r x

end Feit.ScalarOrbitDeterminantNormR5
