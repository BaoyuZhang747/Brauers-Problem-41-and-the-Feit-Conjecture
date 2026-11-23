import Feit.TwistedSemisimple
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Actual split matrix blocks of the twisted algebra

Semisimplicity is consumed from the proved averaging theorem. The split
Wedderburn--Artin theorem in Mathlib then gives an actual algebra equivalence.
The central idempotents and their actual image spaces are constructed from it.
No equality of the block sizes is assumed or asserted here.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains

section Decomposition
variable {P K : Type*} [Group P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)

theorem exists_matrix_blocks [IsAlgClosed K]
    (hchar : ¬ ringChar K ∣ Fintype.card P) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (algebra f hf hn ≃ₐ[K] Π i, Matrix (Fin (d i)) (Fin (d i)) K) := by
  let : IsSemisimpleRing (algebra f hf hn) := isSemisimple_of_char_not_dvd f hf hn hchar
  let : FiniteDimensional K (algebra f hf hn) :=
    FiniteDimensional.of_injective (coordinateEquiv f hf hn).symm.toLinearMap
      (coordinateEquiv f hf hn).symm.injective
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (algebra f hf hn)

end Decomposition

section Blocks
variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A]
variable [DecidableEq ι] (d : ι → ℕ)
variable (E : A ≃ₐ[K] Π i, Matrix (Fin (d i)) (Fin (d i)) K)

def matrixBlockIdempotent (i : ι) : A := E.symm (Pi.single i 1)

@[simp] theorem matrixBlockIdempotent_image (i : ι) :
    E (matrixBlockIdempotent d E i) = Pi.single i 1 := E.apply_symm_apply _

theorem matrixBlockIdempotent_idempotent (i : ι) :
    matrixBlockIdempotent d E i * matrixBlockIdempotent d E i =
      matrixBlockIdempotent d E i := by
  apply E.injective
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem matrixBlockIdempotent_central (i : ι) :
    matrixBlockIdempotent d E i ∈ Subalgebra.center K A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  apply E.injective
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem matrixBlockIdempotent_ne_zero (i : ι) [NeZero (d i)] :
    matrixBlockIdempotent d E i ≠ 0 := by
  intro h
  have := congrArg (fun a : A => E a i) h
  simp at this

/-- The actual image of multiplication by the selected central idempotent. -/
def matrixBlockSpace (i : ι) : Submodule K A :=
  (LinearMap.mulLeft K (matrixBlockIdempotent d E i)).range

theorem mem_matrixBlockSpace_iff (i : ι) (a : A) :
    a ∈ matrixBlockSpace d E i ↔ ∀ j, j ≠ i → E a j = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ j h
    change E (matrixBlockIdempotent d E i * b) j = 0
    simp [h]
  · intro h
    refine ⟨a, E.injective ?_⟩
    change E (matrixBlockIdempotent d E i * a) = E a
    funext j
    by_cases hij : j = i
    · subst j; simp
    · simp [hij, h j hij]

def matrixBlockProjection (i : ι) :
    matrixBlockSpace d E i →ₗ[K] Matrix (Fin (d i)) (Fin (d i)) K :=
  ((LinearMap.proj i).comp E.toLinearMap).comp (matrixBlockSpace d E i).subtype

theorem matrixBlockProjection_injective (i : ι) :
    Function.Injective (matrixBlockProjection d E i) := by
  intro a b hab
  apply Subtype.ext
  apply E.injective
  funext j
  by_cases h : j = i
  · subst j; exact hab
  · rw [(mem_matrixBlockSpace_iff d E i a).mp a.property j h,
      (mem_matrixBlockSpace_iff d E i b).mp b.property j h]

theorem matrixBlockProjection_surjective (i : ι) :
    Function.Surjective (matrixBlockProjection d E i) := by
  intro M
  refine ⟨⟨E.symm (Pi.single i M), ?_⟩, ?_⟩
  · rw [mem_matrixBlockSpace_iff]
    intro j h
    simp [h]
  · change E (E.symm (Pi.single i M)) i = M
    simp

/-- Literal specialization to a full matrix block as a vector space. -/
def matrixBlockEquiv (i : ι) :
    matrixBlockSpace d E i ≃ₗ[K] Matrix (Fin (d i)) (Fin (d i)) K :=
  LinearEquiv.ofBijective (matrixBlockProjection d E i)
    ⟨matrixBlockProjection_injective d E i, matrixBlockProjection_surjective d E i⟩

theorem finrank_matrixBlockSpace (i : ι) :
    Module.finrank K (matrixBlockSpace d E i) = d i * d i := by
  rw [(matrixBlockEquiv d E i).finrank_eq]
  simp [Module.finrank_matrix]

end Blocks
end Feit.TwistedGroupAlgebra
