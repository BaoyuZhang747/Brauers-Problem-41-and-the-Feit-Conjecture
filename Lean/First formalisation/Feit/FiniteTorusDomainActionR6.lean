import Feit.PermutationSquareOrbitEquivR6
import Feit.FiniteTorusCommonLevelPowersR4

/-! Domain automorphisms of the actual finite scalar tori. The map on
characters is inverse pullback, and all orbit and norm compatibilities are
derived from a literal commuting automorphism of the original scalar group.
These are domain actions, not automorphisms of the coefficient field. -/

noncomputable section
namespace Feit.FiniteTorusDomainActionR6
open Function BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open PermutationSquareOrbitEquivR6

variable {T : Type*} [CommGroup T] (φ e : MulAut T) (hc : Commute φ e)

include hc

theorem commute_equiv : Commute φ.toEquiv e.toEquiv := by
  ext x
  exact congrArg (fun f : MulAut T => f x) hc.eq

def scalarEquiv (n : ℕ) : Equiv.Perm (BoundedOrbits φ.toEquiv n) :=
  (orbitEquiv φ.toEquiv e.toEquiv (commute_equiv φ e hc)).subtypeEquiv (by
    intro o
    change (0 < orbitDegree φ.toEquiv o ∧ orbitDegree φ.toEquiv o ≤ n) ↔
      (0 < orbitDegree φ.toEquiv (orbitMap φ.toEquiv e.toEquiv (commute_equiv φ e hc) o) ∧
        orbitDegree φ.toEquiv (orbitMap φ.toEquiv e.toEquiv (commute_equiv φ e hc) o) ≤ n)
    rw [orbit_degree_map])

@[simp] theorem scalarEquiv_degree (n : ℕ) (o : BoundedOrbits φ.toEquiv n) :
    BoundedPermutationOrbitsR3.degree φ.toEquiv (scalarEquiv φ e hc n o) =
      BoundedPermutationOrbitsR3.degree φ.toEquiv o :=
  orbit_degree_map φ.toEquiv e.toEquiv (commute_equiv φ e hc) o.val

def torusEquiv (r : ℕ) : MulAut (fixedTorus φ r) where
  toFun x := ⟨e x.val, by
    change φ^[r] (e x.val) = e x.val
    rw [← aut_pow_apply]
    change ((φ^r)*e) x.val = e x.val
    rw [(hc.pow_left r).eq, MulAut.mul_apply, aut_pow_apply]
    exact congrArg e x.property⟩
  invFun x := ⟨e.symm x.val, by
    change φ^[r] (e.symm x.val) = e.symm x.val
    rw [← aut_pow_apply]
    change ((φ^r)*e⁻¹) x.val = e.symm x.val
    rw [(hc.inv_right.pow_left r).eq, MulAut.mul_apply, aut_pow_apply]
    exact congrArg e.symm x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (e.map_mul x.val y.val)

@[simp] theorem torusEquiv_val (r : ℕ) (x : fixedTorus φ r) :
    (torusEquiv φ e hc r x).val = e x.val := rfl

@[simp] theorem torusEquiv_symm_val (r : ℕ) (x : fixedTorus φ r) :
    ((torusEquiv φ e hc r).symm x).val = e.symm x.val := rfl

theorem scalarOrbit_torusEquiv (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (x : fixedTorus φ r) :
    scalarOrbit φ n r hr hrn (torusEquiv φ e hc r x) =
      scalarEquiv φ e hc n (scalarOrbit φ n r hr hrn x) := by
  apply Subtype.ext
  rfl

theorem torusEquiv_frobenius (r : ℕ) (x : fixedTorus φ r) :
    torusEquiv φ e hc r (torusAutomorphism φ r x) =
      torusAutomorphism φ r (torusEquiv φ e hc r x) := by
  apply Subtype.ext
  exact (congrArg (fun f : MulAut T => f x.val) hc.eq).symm

theorem torusEquiv_symm_frobenius (r : ℕ) (x : fixedTorus φ r) :
    (torusEquiv φ e hc r).symm (torusAutomorphism φ r x) =
      torusAutomorphism φ r ((torusEquiv φ e hc r).symm x) := by
  apply (torusEquiv φ e hc r).injective
  rw [MulEquiv.apply_symm_apply, torusEquiv_frobenius, MulEquiv.apply_symm_apply]

variable (R : Type*) [CommRing R]

def characterEquiv (r : ℕ) : Equiv.Perm (Characters φ r R) where
  toFun ξ := ξ.comp (torusEquiv φ e hc r).symm.toMonoidHom
  invFun ξ := ξ.comp (torusEquiv φ e hc r).toMonoidHom
  left_inv ξ := by
    apply MonoidHom.ext
    intro x
    exact congrArg ξ ((torusEquiv φ e hc r).symm_apply_apply x)
  right_inv ξ := by
    apply MonoidHom.ext
    intro x
    exact congrArg ξ ((torusEquiv φ e hc r).apply_symm_apply x)

@[simp] theorem characterEquiv_apply (r : ℕ) (ξ : Characters φ r R)
    (x : fixedTorus φ r) :
    characterEquiv φ e hc R r ξ x = ξ ((torusEquiv φ e hc r).symm x) := rfl

theorem characterEquiv_commute (r : ℕ) :
    Commute (characterFrobenius φ r R).toEquiv (characterEquiv φ e hc R r) := by
  apply Equiv.ext
  intro ξ
  apply MonoidHom.ext
  intro x
  exact congrArg ξ (torusEquiv_symm_frobenius φ e hc r x)

def dualEquiv (r n : ℕ) : Equiv.Perm (BoundedDualOrbits φ r R n) :=
  (orbitEquiv (characterFrobenius φ r R).toEquiv (characterEquiv φ e hc R r)
    (characterEquiv_commute φ e hc R r)).subtypeEquiv (by
      intro o
      change (0 < orbitDegree (characterFrobenius φ r R).toEquiv o ∧
        orbitDegree (characterFrobenius φ r R).toEquiv o ≤ n) ↔
        (0 < orbitDegree (characterFrobenius φ r R).toEquiv
          (orbitMap _ _ (characterEquiv_commute φ e hc R r) o) ∧
          orbitDegree (characterFrobenius φ r R).toEquiv
            (orbitMap _ _ (characterEquiv_commute φ e hc R r) o) ≤ n)
      rw [orbit_degree_map])

@[simp] theorem dualEquiv_degree (r n : ℕ) (o : BoundedDualOrbits φ r R n) :
    degree φ r R n (dualEquiv φ e hc R r n o) = degree φ r R n o :=
  orbit_degree_map (characterFrobenius φ r R).toEquiv (characterEquiv φ e hc R r)
    (characterEquiv_commute φ e hc R r) o.val

omit R [CommRing R] in
theorem torusEquiv_normTo (m d : ℕ) (hd : d ∣ m) (x : fixedTorus φ m) :
    ScalarTorusNormDivisorsR3.normTo φ m d hd (torusEquiv φ e hc m x) =
      torusEquiv φ e hc d (ScalarTorusNormDivisorsR3.normTo φ m d hd x) := by
  apply Subtype.ext
  exact FiniteTorusNormR3.normProduct_commute (φ^d) e (hc.pow_left d) (m/d) x.val

omit R [CommRing R] in
theorem torusEquiv_symm_normTo (m d : ℕ) (hd : d ∣ m) (x : fixedTorus φ m) :
    ScalarTorusNormDivisorsR3.normTo φ m d hd ((torusEquiv φ e hc m).symm x) =
      (torusEquiv φ e hc d).symm (ScalarTorusNormDivisorsR3.normTo φ m d hd x) := by
  apply (torusEquiv φ e hc d).injective
  rw [MulEquiv.apply_symm_apply, ← torusEquiv_normTo, MulEquiv.apply_symm_apply]

theorem characterEquiv_inflateTo (m d : ℕ) (hd : d ∣ m) (ξ : Characters φ d R) :
    characterEquiv φ e hc R m (ScalarTorusNormDivisorsR3.inflateTo φ m d hd ξ) =
      ScalarTorusNormDivisorsR3.inflateTo φ m d hd (characterEquiv φ e hc R d ξ) := by
  apply MonoidHom.ext
  intro x
  exact congrArg ξ (torusEquiv_symm_normTo φ e hc m d hd x)

theorem characterEquiv_inflate (d j : ℕ) (ξ : Characters φ d R) :
    characterEquiv φ e hc R (d*j) (FiniteTorusNormR3.inflate φ d j ξ) =
      FiniteTorusNormR3.inflate φ d j (characterEquiv φ e hc R d ξ) := by
  apply MonoidHom.ext
  intro x
  apply congrArg ξ
  apply Subtype.ext
  exact FiniteTorusNormR3.normProduct_commute (φ^d) e⁻¹
    (hc.inv_right.pow_left d) j x.val

end Feit.FiniteTorusDomainActionR6
