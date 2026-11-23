import Feit.FiniteTorusDeterminantActionR5
import Feit.FiniteTorusCommonLevelOrbitsR3

/-! The proved degree-one norm twist descends to actual dual Frobenius
orbits and preserves their exact periods. It is a genuine action on the
whole orbit quotient and each bounded-degree universe. Norm inflation
commutes with the action. No character parametrization is assumed. -/

noncomputable section
namespace Feit.FiniteTorusDeterminantOrbitsR5
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusDeterminantActionR5

variable {T : Type*} [CommGroup T] (φ : MulAut T) (d : ℕ)
  (R : Type*) [CommRing R]

theorem characterEquiv_conjugate (ell : Characters φ 1 R) :
    characterEquiv φ d R ell * (characterFrobenius φ d R).toEquiv *
      (characterEquiv φ d R ell)⁻¹ = (characterFrobenius φ d R).toEquiv := by
  apply Equiv.ext
  intro ξ
  change twist φ d R ell (characterFrobenius φ d R (twist φ d R ell⁻¹ ξ)) = _
  rw [twist_frobenius]
  exact congrArg (characterFrobenius φ d R) (twist_right_inverse φ d R ell ξ)

theorem twist_sameCycle (ell : Characters φ 1 R) {ξ η : Characters φ d R}
    (h : Equiv.Perm.SameCycle (characterFrobenius φ d R).toEquiv ξ η) :
    Equiv.Perm.SameCycle (characterFrobenius φ d R).toEquiv
      (twist φ d R ell ξ) (twist φ d R ell η) := by
  have he := h.conj (g := characterEquiv φ d R ell)
  rw [characterEquiv_conjugate] at he
  exact he

theorem twist_sameCycle_iff (ell : Characters φ 1 R) (ξ η : Characters φ d R) :
    Equiv.Perm.SameCycle (characterFrobenius φ d R).toEquiv
      (twist φ d R ell ξ) (twist φ d R ell η) ↔
    Equiv.Perm.SameCycle (characterFrobenius φ d R).toEquiv ξ η := by
  constructor
  · intro h
    simpa only [twist_inverse] using twist_sameCycle φ d R ell⁻¹ h
  · exact twist_sameCycle φ d R ell

theorem twist_minimalPeriod (ell : Characters φ 1 R) (ξ : Characters φ d R) :
    minimalPeriod (characterFrobenius φ d R) (twist φ d R ell ξ) =
      minimalPeriod (characterFrobenius φ d R) ξ := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  have hk := twist_iterate φ d R ell k ξ
  change ((characterFrobenius φ d R)^[k] (twist φ d R ell ξ) =
    twist φ d R ell ξ) ↔ (characterFrobenius φ d R)^[k] ξ = ξ
  constructor
  · intro he
    exact (characterEquiv φ d R ell).injective (hk.trans he)
  · intro he
    exact hk.symm.trans (congrArg (twist φ d R ell) he)

def orbitMap (ell : Characters φ 1 R) : DualOrbits φ d R → DualOrbits φ d R :=
  Quotient.map (twist φ d R ell) (fun _ _ h => twist_sameCycle φ d R ell h)

@[simp] theorem orbitMap_mk (ell : Characters φ 1 R) (ξ : Characters φ d R) :
    orbitMap φ d R ell (Quotient.mk _ ξ) = Quotient.mk _ (twist φ d R ell ξ) := rfl

@[simp] theorem orbitMap_one (o : DualOrbits φ d R) : orbitMap φ d R 1 o = o := by
  induction o using Quotient.inductionOn with
  | h ξ => simp only [orbitMap_mk, twist_one]

theorem orbitMap_mul (ell k : Characters φ 1 R) (o : DualOrbits φ d R) :
    orbitMap φ d R (ell * k) o = orbitMap φ d R ell (orbitMap φ d R k o) := by
  induction o using Quotient.inductionOn with
  | h ξ => simp only [orbitMap_mk, twist_mul]

@[simp] theorem orbitMap_inverse (ell : Characters φ 1 R) (o : DualOrbits φ d R) :
    orbitMap φ d R ell⁻¹ (orbitMap φ d R ell o) = o := by
  induction o using Quotient.inductionOn with
  | h ξ => simp only [orbitMap_mk, twist_inverse]

@[simp] theorem orbitMap_right_inverse (ell : Characters φ 1 R) (o : DualOrbits φ d R) :
    orbitMap φ d R ell (orbitMap φ d R ell⁻¹ o) = o := by
  induction o using Quotient.inductionOn with
  | h ξ => simp only [orbitMap_mk, twist_right_inverse]

@[instance_reducible] def orbitAction : MulAction (Characters φ 1 R) (DualOrbits φ d R) where
  smul := orbitMap φ d R
  one_smul := orbitMap_one φ d R
  mul_smul := orbitMap_mul φ d R

def orbitEquiv (ell : Characters φ 1 R) : Equiv.Perm (DualOrbits φ d R) where
  toFun := orbitMap φ d R ell
  invFun := orbitMap φ d R ell⁻¹
  left_inv := orbitMap_inverse φ d R ell
  right_inv := orbitMap_right_inverse φ d R ell

@[simp] theorem orbitEquiv_apply (ell : Characters φ 1 R) (o : DualOrbits φ d R) :
    orbitEquiv φ d R ell o = orbitMap φ d R ell o := rfl

theorem orbitMap_degree (ell : Characters φ 1 R) (o : DualOrbits φ d R) :
    dualDegree φ d R (orbitMap φ d R ell o) = dualDegree φ d R o := by
  induction o using Quotient.inductionOn with
  | h ξ => exact twist_minimalPeriod φ d R ell ξ

def boundedEquiv (n : ℕ) (ell : Characters φ 1 R) :
    Equiv.Perm (BoundedDualOrbits φ d R n) :=
  (orbitEquiv φ d R ell).subtypeEquiv (by
    intro o
    change (0 < dualDegree φ d R o ∧ dualDegree φ d R o ≤ n) ↔
      (0 < dualDegree φ d R (orbitMap φ d R ell o) ∧
        dualDegree φ d R (orbitMap φ d R ell o) ≤ n)
    rw [orbitMap_degree])

@[simp] theorem boundedEquiv_val (n : ℕ) (ell : Characters φ 1 R)
    (o : BoundedDualOrbits φ d R n) :
    (boundedEquiv φ d R n ell o).val = orbitMap φ d R ell o.val := rfl

theorem boundedEquiv_degree (n : ℕ) (ell : Characters φ 1 R)
    (o : BoundedDualOrbits φ d R n) :
    degree φ d R n (boundedEquiv φ d R n ell o) = degree φ d R n o :=
  orbitMap_degree φ d R ell o.val

@[simp] theorem boundedEquiv_one (n : ℕ) (o : BoundedDualOrbits φ d R n) :
    boundedEquiv φ d R n 1 o = o := by
  apply Subtype.ext
  exact orbitMap_one φ d R o.val

theorem boundedEquiv_mul (n : ℕ) (ell k : Characters φ 1 R)
    (o : BoundedDualOrbits φ d R n) :
    boundedEquiv φ d R n (ell * k) o =
      boundedEquiv φ d R n ell (boundedEquiv φ d R n k o) := by
  apply Subtype.ext
  exact orbitMap_mul φ d R ell k o.val

@[simp] theorem boundedEquiv_symm (n : ℕ) (ell : Characters φ 1 R) :
    (boundedEquiv φ d R n ell).symm = boundedEquiv φ d R n ell⁻¹ := by
  ext o
  rfl

@[instance_reducible] def boundedAction (n : ℕ) : MulAction (Characters φ 1 R) (BoundedDualOrbits φ d R n) where
  smul := fun ell => boundedEquiv φ d R n ell
  one_smul := boundedEquiv_one φ d R n
  mul_smul := boundedEquiv_mul φ d R n

theorem orbitMap_inflate (m : ℕ) (hd : 0 < d) (hdiv : d ∣ m)
    (ell : Characters φ 1 R) (o : DualOrbits φ d R) :
    FiniteTorusCommonLevelOrbitsR3.inflateOrbit φ d m hdiv R (orbitMap φ d R ell o) =
      orbitMap φ m R ell (FiniteTorusCommonLevelOrbitsR3.inflateOrbit φ d m hdiv R o) := by
  induction o using Quotient.inductionOn with
  | h ξ =>
    simp only [orbitMap_mk, FiniteTorusCommonLevelOrbitsR3.inflateOrbit_mk,
      twist_inflateTo φ d R m hd hdiv]

theorem boundedEquiv_inflate (m n : ℕ) (hd : 0 < d) (hdiv : d ∣ m)
    (hnorm : Function.Surjective (ScalarTorusNormDivisorsR3.normTo φ m d hdiv))
    (ell : Characters φ 1 R) (o : BoundedDualOrbits φ d R n) :
    FiniteTorusCommonLevelOrbitsR3.boundedInflate φ d m hdiv R hnorm n
      (boundedEquiv φ d R n ell o) =
    boundedEquiv φ m R n ell
      (FiniteTorusCommonLevelOrbitsR3.boundedInflate φ d m hdiv R hnorm n o) := by
  apply Subtype.ext
  exact orbitMap_inflate φ d R m hd hdiv ell o.val

end Feit.FiniteTorusDeterminantOrbitsR5
