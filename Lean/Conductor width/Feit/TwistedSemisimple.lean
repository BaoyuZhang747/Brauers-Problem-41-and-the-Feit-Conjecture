import Feit.TwistedAveraging
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.CharP.Defs

/-!
# Maschke's argument for the actual twisted group algebra

Every left ideal is split by averaging a genuine vector-space projection.
The sole characteristic hypothesis is that the finite group order is nonzero
in the coefficient field. Neither semisimplicity nor a degree formula is assumed.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains
open scoped BigOperators

variable {P K : Type*} [Group P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)

theorem average_mem (I : Submodule (algebra f hf hn) (algebra f hf hn))
    (π : Module.End K (algebra f hf hn))
    (hπ : ∀ a, π a ∈ I) (a : algebra f hf hn) : average f hf hn π a ∈ I := by
  change ((Fintype.card P : K)⁻¹ • ∑ x : P,
    unitConjugation (basisUnit f hf hn x) π) a ∈ I
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, unitConjugation_apply]
  apply (I.restrictScalars K).smul_mem
  apply I.sum_mem
  intro x _
  exact I.smul_mem (basisUnit f hf hn x : algebra f hf hn) (hπ _)

theorem average_fixed (hcard : (Fintype.card P : K) ≠ 0)
    (I : Submodule (algebra f hf hn) (algebra f hf hn))
    (π : Module.End K (algebra f hf hn))
    (hπ : ∀ a ∈ I, π a = a) (a : algebra f hf hn) (ha : a ∈ I) :
    average f hf hn π a = a := by
  have hterm (x : P) : basisConjugation f hf hn x π a = a := by
    change (basisUnit f hf hn x : algebra f hf hn) *
      π ((↑((basisUnit f hf hn x)⁻¹) : algebra f hf hn) * a) = a
    have hm : (↑((basisUnit f hf hn x)⁻¹) : algebra f hf hn) * a ∈ I :=
      I.smul_mem (↑((basisUnit f hf hn x)⁻¹) : algebra f hf hn) ha
    rw [hπ _ hm, ← mul_assoc, Units.mul_inv, one_mul]
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, hterm,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- Actual semisimplicity, proved by splitting every left ideal. -/
theorem isSemisimple_of_card_ne_zero (hcard : (Fintype.card P : K) ≠ 0) :
    IsSemisimpleRing (algebra f hf hn) where
  exists_isCompl I := by
    obtain ⟨J, hJ⟩ := (I.restrictScalars K).exists_isCompl
    let π : Module.End K (algebra f hf hn) := (I.restrictScalars K).projection J hJ
    have hπmem (a : algebra f hf hn) : π a ∈ I :=
      Submodule.projection_apply_mem hJ a
    have hπfix (a : algebra f hf hn) (ha : a ∈ I) : π a = a :=
      Submodule.projection_apply_of_mem_left hJ ha
    let r : algebra f hf hn →ₗ[algebra f hf hn] I :=
      (averageAlgebraLinear f hf hn π).codRestrict I (average_mem f hf hn I π hπmem)
    refine ⟨LinearMap.ker r, LinearMap.isCompl_of_proj ?_⟩
    intro a
    apply Subtype.ext
    exact average_fixed f hf hn hcard I π hπfix a a.property

/-- The conventional characteristic-not-dividing-order form. -/
theorem isSemisimple_of_char_not_dvd (hchar : ¬ ringChar K ∣ Fintype.card P) :
    IsSemisimpleRing (algebra f hf hn) :=
  isSemisimple_of_card_ne_zero f hf hn
    ((CharP.cast_eq_zero_iff K (ringChar K) (Fintype.card P)).not.mpr hchar)

end Feit.TwistedGroupAlgebra
