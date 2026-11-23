import Feit.HeckeGeneratorSemilinearR16
import Feit.SourceHeckeCornerR2
import Feit.MatrixComponentRangeR14

/-! Rational support fixedness supplies the literal primitive-image,
selected-identity and selected rational-matrix commutation equations used
by the existing constituent-extension return. The chosen splitting and
original action are unchanged. Arbitrary matrices over K are not claimed
fixed by a coefficient automorphism. -/

noncomputable section
namespace Feit.HeckeRationalComponentSemilinearR16
open TensorProduct StandardMatrixProductCornerR2 RationalHeckeCornerR2
open RationalMatrixBaseChangeR2 SourceHeckeCornerR2 MatrixComponentRangeR14
open RationalHeckeSemilinearR2

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

theorem component_rational_eq (i : ι) (B : Matrix (n i) (n i) ℚ) :
    component n ρ (matrixDecomposition n eA ρ α) i (B.map (algebraMap ℚ K)) =
      image ρ α (eA.symm (Pi.single i B)) := by
  change α ((splitBaseChange K n eA).symm (Pi.single i (B.map (algebraMap ℚ K)))) =
    α (1 ⊗ₜ[ℚ] eA.symm (Pi.single i B))
  apply congrArg α
  apply (splitBaseChange K n eA).injective
  rw [AlgEquiv.apply_symm_apply]
  funext j
  rw [splitBaseChange_tmul, eA.apply_symm_apply, one_smul]
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

variable (σ : K ≃+* K)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V) (hS : FixesRationalAction ρ α σ S)

include hS in
theorem image_commutes (e : A) (x : V) :
    S ((image ρ α e).toLinearMap x) = (image ρ α e).toLinearMap (S x) :=
  (commutes_rationalAction ρ α σ S hS e x).symm

include hS in
theorem component_rational_commutes (i : ι) (B : Matrix (n i) (n i) ℚ) (x : V) :
    S (component n ρ (matrixDecomposition n eA ρ α) i (B.map (algebraMap ℚ K)) x) =
      component n ρ (matrixDecomposition n eA ρ α) i (B.map (algebraMap ℚ K)) (S x) := by
  rw [component_rational_eq]
  exact image_commutes ρ α σ S hS _ x

include hS in
theorem component_one_commutes (i : ι) (x : V) :
    S (component n ρ (matrixDecomposition n eA ρ α) i 1 x) =
      component n ρ (matrixDecomposition n eA ρ α) i 1 (S x) := by
  simpa only [Matrix.map_one (algebraMap ℚ K) (map_zero _) (map_one _)] using
    component_rational_commutes n eA ρ α σ S hS i 1 x

theorem generator_compatibilities {J : Type*} (M : CoxeterMatrix J) (q : J → ℚ)
    (eH : CoxeterHeckePresentationR2.Algebra ℚ M q ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
    (β : K ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ M q ≃ₐ[K]
      Representation.IntertwiningMap ρ ρ)
    (hgen : ∀ j x, S (rationalAction ρ β
      (CoxeterHeckePresentationR2.generator ℚ M q j) x) =
      rationalAction ρ β (CoxeterHeckePresentationR2.generator ℚ M q j) (S x))
    (e : CoxeterHeckePresentationR2.Algebra ℚ M q) (i : ι)
    (B : Matrix (n i) (n i) ℚ) :
    (∀ x, S ((image ρ β e).toLinearMap x) = (image ρ β e).toLinearMap (S x)) ∧
    (∀ x, S (component n ρ (matrixDecomposition n eH ρ β) i 1 x) =
      component n ρ (matrixDecomposition n eH ρ β) i 1 (S x)) ∧
    (∀ x, S (component n ρ (matrixDecomposition n eH ρ β) i
        (B.map (algebraMap ℚ K)) x) =
      component n ρ (matrixDecomposition n eH ρ β) i (B.map (algebraMap ℚ K)) (S x)) := by
  have hβ := HeckeGeneratorSemilinearR16.fixesRationalAction_of_generators
    M q ρ β σ S hgen
  exact ⟨image_commutes ρ β σ S hβ e,
    component_one_commutes n eH ρ β σ S hβ i,
    component_rational_commutes n eH ρ β σ S hβ i B⟩

end Feit.HeckeRationalComponentSemilinearR16
