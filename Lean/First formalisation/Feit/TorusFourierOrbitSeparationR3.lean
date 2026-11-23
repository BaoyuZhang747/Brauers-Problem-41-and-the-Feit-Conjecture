import Feit.FiniteCharacterOrbitSeparationR3
import Feit.FixedTorusOrbitComparisonR3

/-! The actual weighted finite-torus Fourier polynomial separates genuine
dual Frobenius orbits. A one-variable zero/one evaluation recovers each
scalar-orbit sum; finite character orthogonality then proves the converse
to Frobenius invariance. Only the fixed torus itself must be finite.
There is no assumed Fourier injectivity, Green-character comparison, or
individual-constituent assertion. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Feit.TorusFourierOrbitSeparationR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
  BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3

variable {T : Type*} [Group T] (φ : MulAut T) (n r : ℕ)
  (hr : 0 < r) (hrn : r ≤ n) [Fintype (fixedTorus φ r)]

/-- Actual evaluation at one selected alphabet variable equal to one and
all remaining variables equal to zero. -/
def orbitEvaluation (o : BoundedOrbits φ.toEquiv n) (j : Fin n) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun ij => if ij = (o,j) then (1 : ℂ) else 0)

theorem orbitEvaluation_power (o o' : BoundedOrbits φ.toEquiv n)
    (j : Fin n) (k : ℕ) (hk : 0 < k) :
    orbitEvaluation φ n o j (orbitPower φ n o' k) = if o' = o then (1 : ℂ) else 0 := by
  classical
  simp only [orbitEvaluation, orbitPower, map_sum, map_pow, MvPolynomial.aeval_X,
    Prod.mk.injEq]
  by_cases ho : o' = o
  · subst o'
    rw [if_pos rfl, Finset.sum_eq_single j]
    · rw [if_pos ⟨rfl,rfl⟩, one_pow]
    · intro i _ hi
      rw [if_neg (fun h => hi h.2), zero_pow hk.ne']
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  · rw [if_neg ho]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (fun h => ho h.1), zero_pow hk.ne']

theorem orbitEvaluation_fourierPower (ξ : fixedTorus φ r →* ℂˣ)
    (o : BoundedOrbits φ.toEquiv n) (j : Fin n) :
    orbitEvaluation φ n o j (fourierPower φ n r hr hrn ξ) =
      (-1 : ℂ) ^ (r-1) * orbitCoefficient φ n r hr hrn ξ o := by
  classical
  have hk (x : fixedTorus φ r) :
      0 < r / degree φ.toEquiv (scalarOrbit φ n r hr hrn x) :=
    Nat.div_pos (Nat.le_of_dvd hr (fixedOrbit_degree_dvd φ.toEquiv n r hr hrn x))
      (degree_pos φ.toEquiv _)
  simp only [fourierPower, map_smul, map_sum, orbitEvaluation_power φ n _ _ j _ (hk _),
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun x : fixedTorus φ r => (ξ x : ℂ))

theorem orbitCoefficient_eq_of_fourierPower_eq (ξ ψ : fixedTorus φ r →* ℂˣ)
    (h : fourierPower φ n r hr hrn ξ = fourierPower φ n r hr hrn ψ)
    (o : BoundedOrbits φ.toEquiv n) :
    orbitCoefficient φ n r hr hrn ξ o = orbitCoefficient φ n r hr hrn ψ o := by
  let j : Fin n := ⟨0, lt_of_lt_of_le hr hrn⟩
  have he := congrArg (orbitEvaluation φ n o j) h
  rw [orbitEvaluation_fourierPower, orbitEvaluation_fourierPower] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

theorem orbitSum_eq_orbitCoefficient (ξ : fixedTorus φ r →* ℂˣ)
    (x : fixedTorus φ r) :
    FiniteCharacterOrbitSeparationR3.orbitSum (torusAutomorphism φ r) ξ
      (Quotient.mk _ x) =
    orbitCoefficient φ n r hr hrn ξ (scalarOrbit φ n r hr hrn x) := by
  classical
  let e : {y : fixedTorus φ r //
      (Quotient.mk _ y : Orbits (torusAutomorphism φ r).toEquiv) = Quotient.mk _ x} ≃
      {y : fixedTorus φ r // scalarOrbit φ n r hr hrn y = scalarOrbit φ n r hr hrn x} :=
    Equiv.subtypeEquivRight (fun y => by
      rw [Quotient.eq, FixedTorusOrbitComparisonR3.scalarOrbit_eq_iff]
      rfl)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Exact finite-level separation. The bound ensures at least one alphabet
variable and a positive exponent for every actual fixed-torus orbit. -/
theorem fourierPower_eq_iff_sameCycle (ξ ψ : fixedTorus φ r →* ℂˣ) :
    fourierPower φ n r hr hrn ξ = fourierPower φ n r hr hrn ψ ↔
      Equiv.Perm.SameCycle (characterFrobenius φ r ℂ).toEquiv ξ ψ := by
  constructor
  · intro h
    apply FiniteCharacterOrbitSeparationR3.sameCycle_of_orbitSum_eq
      (torusAutomorphism φ r) ξ ψ
    intro o
    induction o using Quotient.inductionOn with
    | h x =>
      rw [orbitSum_eq_orbitCoefficient φ n r hr hrn,
        orbitSum_eq_orbitCoefficient φ n r hr hrn]
      exact orbitCoefficient_eq_of_fourierPower_eq φ n r hr hrn ξ ψ h _
  · exact fourierPower_sameCycle φ r ℂ n hr hrn

theorem orbitFourier_injective :
    Function.Injective (orbitFourier φ r ℂ n hr hrn) := by
  intro o p
  induction o using Quotient.inductionOn with
  | h ξ =>
    induction p using Quotient.inductionOn with
    | h ψ =>
      intro h
      exact Quotient.sound ((fourierPower_eq_iff_sameCycle φ n r hr hrn ξ ψ).mp h)

end Feit.TorusFourierOrbitSeparationR3
