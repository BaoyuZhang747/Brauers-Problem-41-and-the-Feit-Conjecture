import Feit.TwistedCenterFree
import Feit.TwistedPrimitiveBlocks

/-!
# The common dimension of actual twisted matrix blocks

The center-module coset coordinates are restricted to the image of a central
element. For a primitive matrix block its central image has dimension one,
so its actual matrix size squared is the radical index.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains ProjectiveObstruction
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {P K : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)

def centralImageSum (z : Subalgebra.center K (algebra f hf hn)) :
    ((P ⧸ radical f hf) → (LinearMap.mulLeft K z).range) →ₗ[K]
      (LinearMap.mulLeft K (z : algebra f hf hn)).range where
  toFun b := ⟨centerModuleEquiv f hf hn (fun q => (b q).val), by
    choose c hc using fun q => (b q).property
    refine ⟨centerModuleEquiv f hf hn c, ?_⟩
    change z • centerModuleEquiv f hf hn c =
      centerModuleEquiv f hf hn (fun q => (b q).val)
    rw [← map_smul]
    apply congrArg (centerModuleEquiv f hf hn)
    funext q
    exact hc q⟩
  map_add' a b := by
    apply Subtype.ext
    exact (centerModuleEquiv f hf hn).map_add _ _
  map_smul' r b := by
    apply Subtype.ext
    exact ((centerModuleEquiv f hf hn).restrictScalars K).map_smul r _

theorem centralImageSum_injective (z : Subalgebra.center K (algebra f hf hn)) :
    Function.Injective (centralImageSum f hf hn z) := by
  intro a b h
  have hh0 : centerModuleEquiv f hf hn (fun q => (a q).val) =
      centerModuleEquiv f hf hn (fun q => (b q).val) :=
    congrArg (fun y : (LinearMap.mulLeft K (z : algebra f hf hn)).range => y.val) h
  have hh := (centerModuleEquiv f hf hn).injective hh0
  funext q
  exact Subtype.ext (congrFun hh q)

theorem centralImageSum_surjective (z : Subalgebra.center K (algebra f hf hn)) :
    Function.Surjective (centralImageSum f hf hn z) := by
  rintro ⟨a, x, hx⟩
  let c := (centerModuleEquiv f hf hn).symm x
  let b : (P ⧸ radical f hf) → (LinearMap.mulLeft K z).range :=
    fun q => ⟨z * c q, ⟨c q, rfl⟩⟩
  refine ⟨b, Subtype.ext ?_⟩
  change centerModuleEquiv f hf hn (z • c) = a
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact hx

/-- The actual image of a central element has one copy of its central image
for each radical coset. This works before choosing any primitive block. -/
def centralImageEquiv (z : Subalgebra.center K (algebra f hf hn)) :
    ((P ⧸ radical f hf) → (LinearMap.mulLeft K z).range) ≃ₗ[K]
      (LinearMap.mulLeft K (z : algebra f hf hn)).range :=
  LinearEquiv.ofBijective (centralImageSum f hf hn z)
    ⟨centralImageSum_injective f hf hn z, centralImageSum_surjective f hf hn z⟩

theorem finrank_centralImage (z : Subalgebra.center K (algebra f hf hn)) :
    Module.finrank K (LinearMap.mulLeft K (z : algebra f hf hn)).range =
      Fintype.card (P ⧸ radical f hf) *
        Module.finrank K (LinearMap.mulLeft K z).range := by
  let : FiniteDimensional K (Subalgebra.center K (algebra f hf hn)) :=
    FiniteDimensional.of_injective (centerCoordinateEquiv f hf hn).toLinearMap
      (centerCoordinateEquiv f hf hn).injective
  rw [← (centralImageEquiv f hf hn z).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Every actual block in any split matrix decomposition has the same square
size, namely the index of the cocycle radical. -/
theorem matrix_block_size_sq {ι : Type*} [DecidableEq ι] (d : ι → ℕ)
    (E : algebra f hf hn ≃ₐ[K] Π i, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : ι) [NeZero (d i)] : d i * d i = Nat.card (P ⧸ radical f hf) := by
  have h := finrank_centralImage f hf hn (centralBlockIdempotent d E i)
  change Module.finrank K (matrixBlockSpace d E i) = _ at h
  rw [finrank_matrixBlockSpace, finrank_centralBlock, mul_one] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- Existence of a split decomposition with the proved, common block degree. -/
theorem exists_matrix_blocks_same_size [IsAlgClosed K]
    (hchar : ¬ ringChar K ∣ Fintype.card P) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (algebra f hf hn ≃ₐ[K] Π i, Matrix (Fin (d i)) (Fin (d i)) K) ∧
      ∀ i, d i * d i = Nat.card (P ⧸ radical f hf) := by
  obtain ⟨n, d, hd, ⟨E⟩⟩ := exists_matrix_blocks f hf hn hchar
  refine ⟨n, d, hd, ⟨E⟩, ?_⟩
  intro i
  let : NeZero (d i) := hd i
  exact matrix_block_size_sq f hf hn d E i

end Feit.TwistedGroupAlgebra
