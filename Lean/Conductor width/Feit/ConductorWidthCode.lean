import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Lattice.Nat

/-! # The full-support covering dimension of an actual binary code

Both minima concern the given submodule of the coordinate space. The
equivalence is proved by spanning a covering list and by taking a basis of
a full-support subspace.
-/

noncomputable section
namespace Feit.ConductorWidth.Code

abbrev F₂ := ZMod 2

variable {I : Type*} [Fintype I]

def FullSupport (B : Submodule F₂ (I → F₂)) : Prop :=
  ∀ i : I, ∃ b : B, (b : I → F₂) i ≠ 0

def WordsCover (B : Submodule F₂ (I → F₂)) (n : ℕ) : Prop :=
  ∃ w : Fin n → B, ∀ i : I, ∃ j, (w j : I → F₂) i ≠ 0

def coveringDimension (B : Submodule F₂ (I → F₂)) : ℕ :=
  sInf {n : ℕ | ∃ D : Submodule F₂ (I → F₂),
    D ≤ B ∧ FullSupport D ∧ Module.finrank F₂ D = n}

def wordWidth (B : Submodule F₂ (I → F₂)) : ℕ :=
  sInf {n : ℕ | WordsCover B n}

theorem wordsCover_iff_exists_subcode_le (B : Submodule F₂ (I → F₂)) (n : ℕ) :
    WordsCover B n ↔ ∃ D : Submodule F₂ (I → F₂),
      D ≤ B ∧ FullSupport D ∧ Module.finrank F₂ D ≤ n := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    let v : Fin n → I → F₂ := fun j => w j
    let D := Submodule.span F₂ (Set.range v)
    refine ⟨D, Submodule.span_le.mpr ?_, ?_, ?_⟩
    · rintro x ⟨j, rfl⟩
      exact (w j).property
    · intro i
      obtain ⟨j, hj⟩ := hw i
      exact ⟨⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩, hj⟩
    · simpa [D, v, Set.finrank] using (finrank_range_le_card (R := F₂) v)
  · rintro ⟨D, hDB, hD, hdim⟩
    let b := Module.finBasis F₂ D
    have hb (i : I) : ∃ j, ((b j : D) : I → F₂) i ≠ 0 := by
      by_contra h
      push_neg at h
      have hz : (LinearMap.proj i).comp D.subtype = 0 := by
        apply b.ext
        intro j
        exact h j
      obtain ⟨x, hx⟩ := hD i
      exact hx (congrArg (fun f : D →ₗ[F₂] F₂ => f x) hz)
    let w : Fin n → B := fun j =>
      if h : j.val < Module.finrank F₂ D then
        ⟨b ⟨j.val, h⟩, hDB (b ⟨j.val, h⟩).property⟩
      else 0
    refine ⟨w, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hb i
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hdim⟩, ?_⟩
    simpa [w, j.isLt] using hj

theorem FullSupport.wordsCover (B : Submodule F₂ (I → F₂)) (hB : FullSupport B) :
    WordsCover B (Module.finrank F₂ B) :=
  (wordsCover_iff_exists_subcode_le B _).mpr ⟨B, le_rfl, hB, le_rfl⟩

theorem FullSupport.wordWidth_spec {B : Submodule F₂ (I → F₂)} (hB : FullSupport B) :
    WordsCover B (wordWidth B) :=
  Nat.sInf_mem (s := {n : ℕ | WordsCover B n})
    ⟨Module.finrank F₂ B, FullSupport.wordsCover B hB⟩

theorem wordWidth_le {B : Submodule F₂ (I → F₂)} {n : ℕ} (hn : WordsCover B n) :
    wordWidth B ≤ n := Nat.sInf_le hn

theorem FullSupport.coveringDimension_spec {B : Submodule F₂ (I → F₂)} (hB : FullSupport B) :
    ∃ D : Submodule F₂ (I → F₂),
      D ≤ B ∧ FullSupport D ∧ Module.finrank F₂ D = coveringDimension B :=
  Nat.sInf_mem (s := {n : ℕ | ∃ D : Submodule F₂ (I → F₂),
    D ≤ B ∧ FullSupport D ∧ Module.finrank F₂ D = n})
      ⟨Module.finrank F₂ B, B, le_rfl, hB, rfl⟩

theorem coveringDimension_le {B D : Submodule F₂ (I → F₂)} (hDB : D ≤ B)
    (hD : FullSupport D) : coveringDimension B ≤ Module.finrank F₂ D :=
  Nat.sInf_le ⟨D, hDB, hD, rfl⟩

theorem coveringDimension_eq_wordWidth {B : Submodule F₂ (I → F₂)} (hB : FullSupport B) :
    coveringDimension B = wordWidth B := by
  apply le_antisymm
  · obtain ⟨D, hDB, hD, hdim⟩ :=
      (wordsCover_iff_exists_subcode_le B _).mp hB.wordWidth_spec
    exact (coveringDimension_le hDB hD).trans hdim
  · obtain ⟨D, hDB, hD, hd⟩ := hB.coveringDimension_spec
    exact wordWidth_le ((wordsCover_iff_exists_subcode_le B _).mpr
      ⟨D, hDB, hD, hd.le⟩)

theorem wordsCover_iff_width_le {B : Submodule F₂ (I → F₂)} (hB : FullSupport B) (n : ℕ) :
    WordsCover B n ↔ coveringDimension B ≤ n := by
  constructor
  · intro h
    rw [coveringDimension_eq_wordWidth hB]
    exact wordWidth_le h
  · intro h
    obtain ⟨D, hDB, hD, hd⟩ := hB.coveringDimension_spec
    exact (wordsCover_iff_exists_subcode_le B _).mpr ⟨D, hDB, hD, hd.le.trans h⟩

end Feit.ConductorWidth.Code
