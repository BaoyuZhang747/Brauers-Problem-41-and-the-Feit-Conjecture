import Feit.MatrixProductConstituentEnumerationR2
import Feit.IsotypicCharacterProjectorR2
import Feit.MatrixComponentRangeR14

/-! The full central block of the same matrix decomposition is the literal
character projector for its chosen constituent. The proof uses the actual
primitive ranges and matrix-unit identity; neither projector equality nor
stability under an outside automorphism is an input. -/
noncomputable section
open scoped BigOperators
namespace Feit.MatrixComponentCharacterProjectorR19
open Representation StandardMatrixProductCornerR2
  MatrixProductConstituentRangesR2 MatrixProductRangeIrreducibilityR2
  MatrixProductConstituentEnumerationR2 RepresentationIdempotentCornerR2
  MatrixComponentRangeR14 IsotypicCharacterProjectorR2

variable {G V ι : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ a, Fintype (n a)] [∀ a, DecidableEq (n a)]
  (ρ : Representation ℂ G V)
  (φ : MatrixProduct (K := ℂ) n ≃ₐ[ℂ] IntertwiningMap ρ ρ)
  (j₀ : ∀ i, n i)

private theorem central_ext_on_chosen
    (P Q : IntertwiningMap ρ ρ)
    (hP : ∀ a : IntertwiningMap ρ ρ, Commute P a)
    (hQ : ∀ a : IntertwiningMap ρ ρ, Commute Q a)
    (hchosen : ∀ i, P * imageIdempotent n ρ φ i (j₀ i) =
      Q * imageIdempotent n ρ φ i (j₀ i)) : P = Q := by
  have hmove (X : IntertwiningMap ρ ρ)
      (hX : ∀ a : IntertwiningMap ρ ρ, Commute X a)
      (a b c : IntertwiningMap ρ ρ) :
      X * (a * b * c) = a * (X * b) * c := by
    calc
      X * (a * b * c) = (X * a) * b * c := by simp only [mul_assoc]
      _ = (a * X) * b * c := by rw [(hX a).eq]
      _ = a * (X * b) * c := by rw [mul_assoc a X b]
  have hmul : P * φ 1 = Q * φ 1 := by
    rw [← chosen_generators_sum n j₀]
    simp only [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_mul, hmove P hP, hmove Q hQ]
    exact congrArg (fun z => φ (matrixUnit n i j (j₀ i)) * z *
      φ (matrixUnit n i (j₀ i) j)) (hchosen i)
  simpa only [map_one, mul_one] using hmul

/-- A chosen matrix block acts as the explicit projector of the same
irreducible constituent, on the full original representation space. -/
theorem character_projector_eq_component
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G W) [IsIrreducible τ] (k : ι)
    (hτ : Nonempty (Representation.Equiv τ
      (rangeRepresentation ρ (imageIdempotent n ρ φ k (j₀ k))))) :
    intertwiner τ ρ = component n ρ φ k 1 := by
  classical
  letI : FiniteDimensional ℂ W :=
    ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible τ
  let P : IntertwiningMap ρ ρ := intertwiner τ ρ
  let Q : IntertwiningMap ρ ρ := component n ρ φ k 1
  have hP (a : IntertwiningMap ρ ρ) : Commute P a := by
    exact IntertwiningMap.ext (operator_natural τ ρ ρ a)
  have hQ (a : IntertwiningMap ρ ρ) : Commute Q a :=
    component_one_central n ρ φ k a
  apply central_ext_on_chosen n ρ φ j₀ P Q hP hQ
  intro i
  let e := imageIdempotent n ρ φ i (j₀ i)
  let σ := rangeRepresentation ρ e
  letI : IsIrreducible σ := range_irreducible n ρ φ i (j₀ i)
  letI : FiniteDimensional ℂ (Range ρ e) :=
    ScalarEndomorphismAbsoluteIrreducibilityR2.finiteDimensional_of_irreducible σ
  have hs : operator τ σ = if i = k then 1 else 0 := by
    rw [operator_on_irreducible]
    by_cases hi : i = k
    · subst i
      simp [σ, e, hτ]
    · have hne : ¬ Nonempty (Representation.Equiv τ σ) := by
        rintro ⟨t⟩
        exact distinct_ranges_not_equivalent n ρ φ j₀ k i (Ne.symm hi)
          ⟨hτ.some.symm.trans t⟩
      rw [if_neg hne, if_neg hi]
  have hPe : P * e = if i = k then e else 0 := by
    have hn := operator_natural τ σ ρ (rangeInclusion n ρ φ i (j₀ i))
    rw [hs] at hn
    apply IntertwiningMap.ext
    ext v
    let z : Range ρ e :=
      ⟨moduleEnd ρ e (ρ.asModuleEquiv.symm v), ρ.asModuleEquiv.symm v, rfl⟩
    have hz := LinearMap.congr_fun hn z
    by_cases hi : i = k
    · rw [if_pos hi] at hz ⊢
      change operator τ ρ (e v) = e v at hz
      exact hz
    · rw [if_neg hi] at hz ⊢
      change operator τ ρ (e v) = 0 at hz
      exact hz
  have hQe : Q * e = if i = k then e else 0 := by
    by_cases hi : i = k
    · subst i
      apply φ.symm.injective
      simp only [Q, e, component, imageIdempotent, map_mul,
        AlgEquiv.symm_apply_apply, if_pos rfl]
      funext a
      by_cases ha : a = k
      · subst a
        simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, standardIdempotent]
        simp
      · simp [standardIdempotent, ha, Ne.symm ha]
    · rw [if_neg hi]
      apply φ.symm.injective
      simp only [Q, e, component, imageIdempotent, map_mul,
        AlgEquiv.symm_apply_apply, map_zero]
      funext a
      by_cases ha : a = i
      · subst a
        simp [standardIdempotent, hi]
      · simp [standardIdempotent, ha, Ne.symm ha]
  exact hPe.trans hQe.symm

/-- The operator equality uses the full central block identity, rather than
a primitive rank-one projector within that block. -/
theorem character_operator_eq_component
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G W) [IsIrreducible τ] (k : ι)
    (hτ : Nonempty (Representation.Equiv τ
      (rangeRepresentation ρ (imageIdempotent n ρ φ k (j₀ k))))) :
    operator τ ρ = (component n ρ φ k 1).toLinearMap :=
  congrArg IntertwiningMap.toLinearMap
    (character_projector_eq_component n ρ φ j₀ τ k hτ)

end Feit.MatrixComponentCharacterProjectorR19
