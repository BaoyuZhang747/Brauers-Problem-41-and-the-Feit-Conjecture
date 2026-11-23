import Feit.SelectedCentralScalarR6
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! The literal weighted character quotient for a finite group is an integer
when the integer weights are conjugacy invariant and supported on involutions.
Centrality, rationality and integrality are derived. This does not construct
the original Harish-Chandra parameter exponents or a deformation label. -/
noncomputable section
open scoped BigOperators

namespace Feit.WeightedInvolutionCharacterScalarR24

variable {G : Type*} [Group G] [Fintype G]

def scalar (w : G → ℤ) (χ : OrdinaryIrreducibleCharacter G) : ℂ :=
  (∑ g : G, (w g : ℂ) * χ.character g) / (χ.degree : ℂ)

theorem weighted_sum_eq_scalar (w : G → ℤ)
    (hconj : ∀ h g : G, w (h * g * h⁻¹) = w g)
    (χ : OrdinaryIrreducibleCharacter G) :
    (∑ g : G, (w g : ℂ) • χ.representation g) =
      scalar w χ • (1 : Module.End ℂ (Fin χ.dimension → ℂ)) := by
  classical
  letI : Representation.IsIrreducible χ.representation := χ.irreducible
  let A : Module.End ℂ (Fin χ.dimension → ℂ) :=
    ∑ g : G, (w g : ℂ) • χ.representation g
  obtain ⟨c, hc⟩ := scalar_linearMap_of_commutes χ.representation A (by
    intro h
    change A * χ.representation h = χ.representation h * A
    symm
    dsimp only [A]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← map_mul]
    apply Fintype.sum_equiv (MulAut.conj h).toEquiv
    intro g
    change (w g : ℂ) • χ.representation (h * g) =
      (w (h * g * h⁻¹) : ℂ) • χ.representation ((h * g * h⁻¹) * h)
    rw [hconj h g]
    simp only [mul_assoc, inv_mul_cancel, mul_one])
  have ht := congrArg (LinearMap.trace ℂ (Fin χ.dimension → ℂ)) hc
  have htrace : (∑ g : G, (w g : ℂ) * χ.character g) =
      c * (χ.degree : ℂ) := by
    simpa [A, OrdinaryIrreducibleCharacter.character, Representation.character,
      smul_eq_mul] using ht
  have hscalar : scalar w χ = c := by
    exact (div_eq_iff (Nat.cast_ne_zero.mpr χ.degree_pos.ne')).mpr htrace
  rw [hscalar]
  exact hc

theorem scalar_isIntegral (w : G → ℤ)
    (hconj : ∀ h g : G, w (h * g * h⁻¹) = w g)
    (χ : OrdinaryIrreducibleCharacter G) : IsIntegral ℤ (scalar w χ) := by
  classical
  letI : Nonempty (Fin χ.dimension) := ⟨⟨0, χ.degree_pos⟩⟩
  letI : Module.Finite ℤ (MonoidAlgebra ℤ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  let z : MonoidAlgebra ℤ G := ∑ g : G, MonoidAlgebra.single g (w g)
  let f : MonoidAlgebra ℤ G →ₐ[ℤ] Module.End ℂ (Fin χ.dimension → ℂ) :=
    MonoidAlgebra.lift ℤ _ G χ.representation
  have hz : IsIntegral ℤ (f z) := (IsIntegral.of_finite ℤ z).map f
  have hf : f z = ∑ g : G, (w g : ℂ) • χ.representation g := by
    simp only [f, z, map_sum, MonoidAlgebra.lift_single]
    apply Finset.sum_congr rfl
    intro g _
    exact (Int.cast_smul_eq_zsmul ℂ (w g) (χ.representation g)).symm
  rw [hf, weighted_sum_eq_scalar w hconj χ] at hz
  apply (isIntegral_algebraMap_iff
    (FaithfulSMul.algebraMap_injective ℂ (Module.End ℂ (Fin χ.dimension → ℂ)))).mp
  simpa only [Algebra.algebraMap_eq_smul_one] using hz

theorem character_mem_rationals_of_involution
    (χ : OrdinaryIrreducibleCharacter G) (g : G) (hg : g ^ 2 = 1) :
    χ.character g ∈ (⊥ : IntermediateField ℚ ℂ) := by
  change LinearMap.trace ℂ _ (χ.representation g) ∈ _
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IntermediateField.multiset_sum_mem
  intro z hz
  have hroot : (χ.representation g).charpoly.IsRoot z :=
    (Polynomial.mem_roots (χ.representation g).charpoly_monic.ne_zero).mp hz
  have heigen :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (χ.representation g) z).mpr hroot
  obtain ⟨v, hv⟩ := heigen.exists_hasEigenvector
  have hp : (χ.representation g) ^ 2 = 1 := by rw [← map_pow, hg, map_one]
  have hvp := hv.pow_apply 2
  rw [hp, Module.End.one_apply] at hvp
  have hz2 : z ^ 2 = 1 := by
    apply smul_left_injective ℂ hv.2
    simpa only [one_smul] using hvp.symm
  rcases sq_eq_one_iff.mp hz2 with rfl | rfl
  · exact IntermediateField.one_mem _
  · exact (⊥ : IntermediateField ℚ ℂ).neg_mem (IntermediateField.one_mem _)

theorem scalar_mem_rationals (w : G → ℤ)
    (hinv : ∀ g : G, w g ≠ 0 → g ^ 2 = 1)
    (χ : OrdinaryIrreducibleCharacter G) :
    scalar w χ ∈ (⊥ : IntermediateField ℚ ℂ) := by
  classical
  apply IntermediateField.div_mem
  · apply IntermediateField.sum_mem
    intro g _
    by_cases hg : w g = 0
    · simpa only [hg, Int.cast_zero, zero_mul] using
        (⊥ : IntermediateField ℚ ℂ).zero_mem
    · exact (⊥ : IntermediateField ℚ ℂ).mul_mem
        ((⊥ : IntermediateField ℚ ℂ).intCast_mem (w g))
        (character_mem_rationals_of_involution χ g (hinv g hg))
  · exact (⊥ : IntermediateField ℚ ℂ).natCast_mem χ.degree

/-- The integer is the literal weighted trace quotient on the same irreducible
character, not a supplied scalar or a substituted label. -/
theorem scalar_eq_int (w : G → ℤ)
    (hconj : ∀ h g : G, w (h * g * h⁻¹) = w g)
    (hinv : ∀ g : G, w g ≠ 0 → g ^ 2 = 1)
    (χ : OrdinaryIrreducibleCharacter G) :
    ∃ c : ℤ, (c : ℂ) =
      (∑ g : G, (w g : ℂ) * χ.character g) / (χ.degree : ℂ) := by
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (scalar_mem_rationals w hinv χ)
  have hqint : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    rw [hq]
    exact scalar_isIntegral w hconj χ
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
  refine ⟨c, ?_⟩
  change (c : ℂ) = scalar w χ
  rw [← hq, ← hc]
  simp

end Feit.WeightedInvolutionCharacterScalarR24
