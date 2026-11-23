import Feit.FiniteTorusDomainActionR6

/-! A literal change of variables in the actual finite Fourier sum. A
commuting scalar-group automorphism permutes scalar alphabets and acts on
characters by inverse pullback. No formula covariance is assumed. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusDomainFourierR6
open MvPolynomial FiniteTorusDomainActionR6 FiniteTorusCharacterFourierR3
open BoundedPermutationOrbitsR3

variable {T : Type*} [CommGroup T] (φ e : MulAut T) (hc : Commute φ e)
  {R : Type*} [CommRing R] (n : ℕ)

def outerMap : MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R →ₐ[R]
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R :=
  rename (fun v => (scalarEquiv φ e hc n v.1, v.2))

theorem outerMap_orbitPower (o : BoundedOrbits φ.toEquiv n) (j : ℕ) :
    outerMap φ e hc n (orbitPower (R := R) φ n o j) =
      orbitPower (R := R) φ n (scalarEquiv φ e hc n o) j := by
  simp only [outerMap, orbitPower, map_sum, map_pow, rename_X]

theorem fourierPower_domain (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    [Fintype (fixedTorus φ r)] [Fintype (BoundedOrbits φ.toEquiv n)]
    (ξ : fixedTorus φ r →* Rˣ) :
    outerMap φ e hc n (fourierPower φ n r hr hrn ξ) =
      fourierPower φ n r hr hrn (characterEquiv φ e hc R r ξ) := by
  simp only [fourierPower, map_smul, map_sum, outerMap_orbitPower]
  congr 1
  have he := Equiv.sum_comp (torusEquiv φ e hc r).toEquiv
    (fun x : fixedTorus φ r =>
      (characterEquiv φ e hc R r ξ x : R) •
        orbitPower (R := R) φ n (scalarOrbit φ n r hr hrn x)
          (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn x)))
  change (∑ x : fixedTorus φ r,
    (characterEquiv φ e hc R r ξ (torusEquiv φ e hc r x) : R) •
      orbitPower (R := R) φ n (scalarOrbit φ n r hr hrn (torusEquiv φ e hc r x))
        (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn (torusEquiv φ e hc r x)))) = _ at he
  simp only [characterEquiv_apply,
    MulEquiv.symm_apply_apply, scalarOrbit_torusEquiv, scalarEquiv_degree] at he
  exact he

end Feit.FiniteTorusDomainFourierR6
