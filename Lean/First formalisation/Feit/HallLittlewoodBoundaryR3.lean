import Feit.HallLittlewoodFractionR3

/-! Boundary checks for the literal finite Hall--Littlewood expression.
The empty alphabet gives one; one variable gives its actual part monomial.
The normalization at parameter one is the product of the positive integers
arising in each multiplicity factorial. No fraction-field specialization map
at t=0 or t=1 is postulated: those displayed evaluations are of the actual
integer normalization polynomial only. -/

noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodBoundaryR3
open HallLittlewoodFractionR3

theorem qFactorial_eval_one (m : ℕ) :
    Polynomial.eval 1 (qFactorial m) = ∏ j ∈ Finset.range m, (j + 1 : ℤ) := by
  change Polynomial.evalRingHom (1 : ℤ) (qFactorial m) = _
  simp [qFactorial, map_prod, map_sum]

theorem normalization_eval_one {n : ℕ} (μ : Fin n → ℕ) :
    Polynomial.eval 1 (normalization μ) =
      ∏ a ∈ Finset.univ.image μ, ∏ j ∈ Finset.range (multiplicity μ a), (j + 1 : ℤ) := by
  change Polynomial.evalRingHom (1 : ℤ) (normalization μ) = _
  simp [normalization, map_prod, qFactorial_eval_one]

@[simp] theorem normalization_empty (μ : Fin 0 → ℕ) : normalization μ = 1 := by
  simp [normalization]

@[simp] theorem pairs_empty : pairs 0 = ∅ := by simp [pairs]

@[simp] theorem vandermonde_empty : vandermonde 0 = 1 := by
  simp [vandermonde]

@[simp] theorem seed_empty (μ : Fin 0 → ℕ) : seed μ = 1 := by
  simp [seed]

@[simp] theorem symmetrization_empty (μ : Fin 0 → ℕ) : symmetrization μ = 1 := by
  simp [symmetrization]

@[simp] theorem hallLittlewood_empty (μ : Fin 0 → ℕ) : hallLittlewood μ = 1 := by
  simp [hallLittlewood]

@[simp] theorem normalization_single (μ : Fin 1 → ℕ) : normalization μ = 1 := by
  have hm : multiplicity μ (μ 0) = 1 := by
    unfold multiplicity
    have hf : Finset.univ.filter (fun i : Fin 1 => μ i = μ 0) = Finset.univ := by
      apply Finset.filter_eq_self.mpr
      intro i _
      exact congrArg μ (Subsingleton.elim i 0)
    rw [hf, Finset.card_univ, Fintype.card_fin]
  simpa only [normalization, Finset.univ_unique, Finset.image_singleton,
    Finset.prod_singleton, Fin.default_eq_zero, hm] using qFactorial_one

@[simp] theorem pairs_single : pairs 1 = ∅ := by
  simp [pairs]

@[simp] theorem vandermonde_single : vandermonde 1 = 1 := by
  simp [vandermonde]

@[simp] theorem seed_single (μ : Fin 1 → ℕ) : seed μ = coordinate 0 ^ μ 0 := by
  simp [seed, Finset.univ_unique]

@[simp] theorem symmetrization_single (μ : Fin 1 → ℕ) :
    symmetrization μ = coordinate 0 ^ μ 0 := by
  simp [symmetrization, Finset.univ_unique]

/-- Includes the zero part: the one-variable zero partition gives one. -/
@[simp] theorem hallLittlewood_single (μ : Fin 1 → ℕ) :
    hallLittlewood μ = coordinate 0 ^ μ 0 := by
  simp [hallLittlewood]

end Feit.HallLittlewoodBoundaryR3
