import Feit.CenteredLinearScalarElementR5
import Feit.WeightedScalarBlockFiltrationR5

/-!
The actual centralizer in each positive weighted unipotent subgroup of the
one-string scalar. For x != 1, commuting is exactly vanishing of entries
between the chosen string and the remaining strings. The centralizer is
the image of the injective product homomorphism on those literal index fibers.

Primary application: uniform_staircases.tex 154--160, in the r>2, a>=2 branch.
The shared geometric pattern is unequal_staircases.tex 252--290. Empty
complement fibers are harmless; no second nonempty factor is asserted for
a single string. The restricted original theta is recorded by its exact
trace formula. Heisenberg-character transport and value evaluation remain open.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredLinearScalarCentralizerR5
open CenteredJordanSumR2 CenteredLinearScalarElementR5
open CenteredBlockScalarCentralizerR3 MatrixWeightTracePairingR2
open WeightedZeroGradeBlocksR3 WeightedScalarBlockFiltrationR5
open WeightedUnipotentSubgroupsR2

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S)

/-- The two actual scalar eigenspaces: chosen string has label one. -/
def color (i : Index lengths) : ℤ := if i.1 = s₀ then 1 else 0

omit [Fintype S] in
theorem color_eq_one_iff (i : Index lengths) : color lengths s₀ i = 1 ↔ i.1 = s₀ := by
  simp [color]

omit [Fintype S] in
theorem color_eq_zero_iff (i : Index lengths) : color lengths s₀ i = 0 ↔ i.1 ≠ s₀ := by
  simp [color]

theorem scalarHom_matrix (x : Kˣ) :
    (scalarHom K lengths s₀ x).val =
      Matrix.diagonal (fun i : Index lengths => if i.1 = s₀ then (x : K) else 1) := by
  change blockScalar lengths (fun s => ((coordinates K s₀ x s : Kˣ) : K)) = _
  rw [blockScalar_eq_diagonal]
  congr 1
  funext i
  by_cases hi : i.1 = s₀ <;> simp [coordinates, hi]

theorem scalar_commutes_iff (x : Kˣ) (hx : x ≠ 1)
    (X : Matrix (Index lengths) (Index lengths) K) :
    (scalarHom K lengths s₀ x).val * X = X * (scalarHom K lengths s₀ x).val ↔
      X ∈ grade K (color lengths s₀) 0 := by
  have hxv : (x : K) ≠ 1 := fun h => hx (Units.ext h)
  rw [scalarHom_matrix]
  constructor
  · intro h i j hij
    have he := congrArg (fun M : Matrix (Index lengths) (Index lengths) K => M i j) h
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    by_cases hi : i.1 = s₀ <;> by_cases hj : j.1 = s₀
    · simp [color, hi, hj] at hij
    · simp only [if_pos hi, if_neg hj, mul_one] at he
      have hz : ((x : K) - 1) * X i j = 0 := by rw [sub_mul, one_mul, he, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hxv)
    · simp only [if_neg hi, if_pos hj, one_mul] at he
      have hz : ((x : K) - 1) * X i j = 0 := by
        rw [sub_mul, one_mul, mul_comm (x : K), ← he, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hxv)
    · simp [color, hi, hj] at hij
  · intro h
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i.1 = s₀ <;> by_cases hj : j.1 = s₀
    · simp [hi, hj, mul_comm]
    · have hz := h i j (by simp [color, hi, hj])
      simp [hi, hj, hz]
    · have hz := h i j (by simp [color, hi, hj])
      simp [hi, hj, hz]
    · simp [hi, hj]

/-- Literal intersection of C_GL(z) with the original U_t. -/
def centralizer (x : Kˣ) (t : ℤ) (ht : 0 < t) :
    Subgroup (unitSubgroup K (weights lengths) t ht) :=
  (Subgroup.centralizer {scalarHom K lengths s₀ x}).subgroupOf
    (unitSubgroup K (weights lengths) t ht)

theorem mem_centralizer_iff (x : Kˣ) (t : ℤ) (ht : 0 < t)
    (u : unitSubgroup K (weights lengths) t ht) :
    u ∈ centralizer K lengths s₀ x t ht ↔
      (scalarHom K lengths s₀ x).val * u.val.val =
        u.val.val * (scalarHom K lengths s₀ x).val := by
  change u.val ∈ Subgroup.centralizer {scalarHom K lengths s₀ x} ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => congrArg Units.val h.symm, fun h => Units.ext h.symm⟩

theorem centralizer_eq_range (x : Kˣ) (hx : x ≠ 1) (t : ℤ) (ht : 0 < t) :
    centralizer K lengths s₀ x t ht =
      (filteredHom (color lengths s₀) (weights lengths) K t ht).range := by
  ext u
  rw [mem_centralizer_iff, scalar_commutes_iff K lengths s₀ x hx,
    filteredHom_range_iff]

theorem first_centralizer_eq_range (x : Kˣ) (hx : x ≠ 1) :
    centralizer K lengths s₀ x 1 (by decide) =
      (filteredHom (color lengths s₀) (weights lengths) K 1 (by decide)).range :=
  centralizer_eq_range K lengths s₀ x hx 1 (by decide)

theorem second_centralizer_eq_range (x : Kˣ) (hx : x ≠ 1) :
    centralizer K lengths s₀ x 2 (by decide) =
      (filteredHom (color lengths s₀) (weights lengths) K 2 (by decide)).range :=
  centralizer_eq_range K lengths s₀ x hx 2 (by decide)

omit [Fintype S] in
theorem shift_mem_color_grade :
    shiftOperator lengths K ∈ grade K (color lengths s₀) 0 := by
  intro i j hij
  have hst : i.1 ≠ j.1 := by
    intro h
    apply hij
    simp [color, h]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ hst

theorem trace_shift_filteredHom (t : ℤ) (ht : 0 < t)
    (u : FilteredProduct (color lengths s₀) (weights lengths) K t ht) :
    Matrix.trace (shiftOperator lengths K *
      ((filteredHom (color lengths s₀) (weights lengths) K t ht u).val.val - 1)) =
      ∑ a, Matrix.trace (extract (color lengths s₀) K (shiftOperator lengths K) a *
        ((u a).val.val - 1)) :=
  trace_mul_filteredHom (color lengths s₀) (weights lengths) K _
    (shift_mem_color_grade K lengths s₀) t ht u

variable [Finite K]

/-- The same criterion on the actual SL-image centralizer occurring in the
passed selected-constituent formula. -/
theorem normalImage_centralizer_iff (x : Kˣ) (hx : x ^ lengths s₀ = 1)
    (hxne : x ≠ 1) (u : normalImage K lengths) :
    u ∈ CoprimeWeightedCosetAverageR3.centralizer (normalImage K lengths)
      (normalizerElement K lengths s₀ x hx) ↔
        (Matrix.SpecialLinearGroup.toGL u.val).val ∈ grade K (color lengths s₀) 0 := by
  rw [CoprimeWeightedCosetAverageR3.mem_centralizer_iff]
  change special K lengths s₀ x hx * u.val = u.val * special K lengths s₀ x hx ↔ _
  constructor
  · intro h
    have he := congrArg Matrix.SpecialLinearGroup.toGL h
    simp only [map_mul, toGL_special] at he
    exact (scalar_commutes_iff K lengths s₀ x hxne _).mp (congrArg Units.val he)
  · intro h
    apply Matrix.SpecialLinearGroup.toGL_injective
    simp only [map_mul, toGL_special]
    apply Units.ext
    exact (scalar_commutes_iff K lengths s₀ x hxne _).mpr h

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

omit [Finite K] in
/-- The unchanged original theta on U2, with only its matrix trace decomposed. -/
theorem theta_filteredHom
    (u : FilteredProduct (color lengths s₀) (weights lengths) K 2 (by decide)) :
    (WeightedUnipotentTraceCharacterR2.theta p (weights lengths)
      (shiftOperator lengths K) (shiftOperator_mem_grade lengths K)
      (filteredHom (color lengths s₀) (weights lengths) K 2 (by decide) u) : ℂ) =
      FiniteAdditiveCharacterFieldR2.primeCharacter p
        (Algebra.trace (ZMod p) K (∑ a, Matrix.trace
          (extract (color lengths s₀) K (shiftOperator lengths K) a *
            ((u a).val.val - 1)))) := by
  rw [WeightedUnipotentTraceCharacterR2.theta_apply, trace_shift_filteredHom]

end Feit.CenteredLinearScalarCentralizerR5
