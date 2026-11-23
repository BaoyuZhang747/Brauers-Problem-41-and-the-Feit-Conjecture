import Feit.WeightedZeroGradeBlocksR3
import Feit.WeightedUnipotentSubgroupsR2

/-!
Positive weighted matrix subgroups on the literal fibers of a scalar-block
label. The block insertion is an injective group homomorphism, and its image
consists exactly of the original filtered units with zero cross-block entries.
The original matrix trace is retained. No Heisenberg character transport or
character-value evaluation is asserted.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.WeightedScalarBlockFiltrationR5
open WeightedZeroGradeBlocksR3 WeightedMatrixFiltrationR2
open WeightedUnipotentSubgroupsR2 MatrixWeightTracePairingR2

variable {n : Type*} [Fintype n] [DecidableEq n]
  (c w : n → ℤ) (K : Type*) [Field K]

def fiberWeights (a : Weight c) (i : Fiber c a) : ℤ := w i.val

theorem blockEmbedding_filtration_iff (t : ℤ) (B : BlockProduct c K) :
    blockEmbedding c K B ∈ filtration K w t ↔
      ∀ a, B a ∈ filtration K (fiberWeights c w a) t := by
  constructor
  · intro h a i j hij
    simpa only [blockEmbedding_fiber] using h i.val j.val hij
  · intro h i j hij
    obtain ⟨⟨a, i⟩, rfl⟩ := (indexEquiv c).surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := (indexEquiv c).surjective j
    rw [blockEmbedding_reindex]
    by_cases hab : a = b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq]
      exact h a i j hij
    · exact Matrix.blockDiagonal'_apply_ne _ _ _ hab

omit [Fintype n] [DecidableEq n] in
theorem extract_filtration (t : ℤ) (X : Matrix n n K)
    (hX : X ∈ filtration K w t) (a : Weight c) :
    extract c K X a ∈ filtration K (fiberWeights c w a) t :=
  fun i j hij => hX i.val j.val hij

def blockUnit (u : ∀ a : Weight c, (Matrix (Fiber c a) (Fiber c a) K)ˣ) :
    (Matrix n n K)ˣ where
  val := blockEmbedding c K (fun a => (u a).val)
  inv := blockEmbedding c K (fun a => (u a).inv)
  val_inv := by
    rw [← map_mul]
    have h : (fun a => (u a).val) * (fun a => (u a).inv) = 1 := by
      funext a
      exact (u a).val_inv
    rw [h, map_one]
  inv_val := by
    rw [← map_mul]
    have h : (fun a => (u a).inv) * (fun a => (u a).val) = 1 := by
      funext a
      exact (u a).inv_val
    rw [h, map_one]

def blockUnitHom : (∀ a : Weight c, (Matrix (Fiber c a) (Fiber c a) K)ˣ) →*
    (Matrix n n K)ˣ where
  toFun := blockUnit c K
  map_one' := by
    apply Units.ext
    exact map_one (blockEmbedding c K)
  map_mul' u v := by
    apply Units.ext
    exact map_mul (blockEmbedding c K) (fun a => (u a).val) (fun a => (v a).val)

@[simp] theorem blockUnitHom_val
    (u : ∀ a : Weight c, (Matrix (Fiber c a) (Fiber c a) K)ˣ) :
    (blockUnitHom c K u).val = blockEmbedding c K (fun a => (u a).val) := rfl

theorem blockUnitHom_injective : Function.Injective (blockUnitHom c K) := by
  intro u v h
  have he := blockEmbedding_injective c K (congrArg Units.val h)
  funext a
  exact Units.ext (congrFun he a)

abbrev FilteredProduct (t : ℤ) (ht : 0 < t) :=
  ∀ a : Weight c, unitSubgroup K (fiberWeights c w a) t ht

def filteredHom (t : ℤ) (ht : 0 < t) :
    FilteredProduct c w K t ht →* unitSubgroup K w t ht where
  toFun u := ⟨blockUnitHom c K (fun a => (u a).val), by
    change blockEmbedding c K (fun a => (u a).val.val) - 1 ∈ filtration K w t
    rw [← map_one (blockEmbedding c K), ← map_sub]
    exact (blockEmbedding_filtration_iff c w K t _).mpr (fun a => (u a).property)⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (blockUnitHom c K)
  map_mul' u v := by
    apply Subtype.ext
    exact map_mul (blockUnitHom c K) (fun a => (u a).val) (fun a => (v a).val)

@[simp] theorem filteredHom_val (t : ℤ) (ht : 0 < t)
    (u : FilteredProduct c w K t ht) :
    (filteredHom c w K t ht u).val.val =
      blockEmbedding c K (fun a => (u a).val.val) := rfl

theorem filteredHom_injective (t : ℤ) (ht : 0 < t) :
    Function.Injective (filteredHom c w K t ht) := by
  intro u v h
  have he := blockUnitHom_injective c K (congrArg Subtype.val h)
  funext a
  exact Subtype.ext (congrFun he a)

theorem filteredHom_range_iff (t : ℤ) (ht : 0 < t)
    (u : unitSubgroup K w t ht) :
    u ∈ (filteredHom c w K t ht).range ↔ u.val.val ∈ grade K c 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact blockEmbedding_mem c K _
  · intro hu
    let X := u.val.val - 1
    have hX : X ∈ grade K c 0 := by
      exact (grade K c 0).sub_mem hu (show (1 : Matrix n n K) ∈ grade K c 0 from
        (zeroGrade c K).one_mem)
    let v : FilteredProduct c w K t ht := fun a =>
      oneAddEquiv K (fiberWeights c w a) t ht
        ⟨extract c K X a, extract_filtration c w K t X u.property a⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change blockEmbedding c K (fun a => (oneAddUnit (fiberWeights c w a) t ht
      (extract c K X a) (extract_filtration c w K t X u.property a)).val) = u.val.val
    simp only [oneAddUnit_val]
    change blockEmbedding c K (1 + extract c K X) = u.val.val
    rw [map_add, map_one, blockEmbedding_extract c K X hX]
    dsimp [X]
    abel

theorem trace_blockEmbedding (B : BlockProduct c K) :
    Matrix.trace (blockEmbedding c K B) = ∑ a, Matrix.trace (B a) := by
  unfold Matrix.trace
  calc
    _ = ∑ i : (Σ a : Weight c, Fiber c a), B i.1 i.2 i.2 := by
      symm
      apply Fintype.sum_equiv (indexEquiv c)
      rintro ⟨a, i⟩
      exact (blockEmbedding_fiber c K B a i i).symm
    _ = _ := Fintype.sum_sigma _

theorem trace_mul_filteredHom (D : Matrix n n K) (hD : D ∈ grade K c 0)
    (t : ℤ) (ht : 0 < t) (u : FilteredProduct c w K t ht) :
    Matrix.trace (D * ((filteredHom c w K t ht u).val.val - 1)) =
      ∑ a, Matrix.trace (extract c K D a * ((u a).val.val - 1)) := by
  rw [filteredHom_val, ← blockEmbedding_extract c K D hD,
    ← map_one (blockEmbedding c K), ← map_sub, ← map_mul, trace_blockEmbedding]
  rw [extract_blockEmbedding]
  rfl

end Feit.WeightedScalarBlockFiltrationR5
