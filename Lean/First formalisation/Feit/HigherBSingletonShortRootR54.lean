import Feit.OddOrthogonalSpinorTorusR34
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The literal three-coordinate short-root element in the higher-B
singleton proof, on (e4,c,f4). This file constructs only that displayed
one-parameter matrix and its elementary consequences. The embedding of
its range in the original orthogonal group is explicit interpretation
data; no embedding of all SL3 into this three-dimensional block is used.
No lower line, matched pair or source conclusion is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonShortRootR54
open Matrix OddOrthogonalSpinorTorusR34
open scoped MatrixGroups

variable {F : Type*} [Field F]

def shortMatrix (t : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 2 * t, -(t ^ 2); 0, 1, -t; 0, 0, 1]

def shortHom : Multiplicative F →* SL(3, F) where
  toFun t := ⟨shortMatrix t.toAdd, by simp [shortMatrix, Matrix.det_fin_three]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shortMatrix]
  map_mul' s t := by
    apply Subtype.ext
    change shortMatrix (s.toAdd + t.toAdd) = shortMatrix s.toAdd * shortMatrix t.toAdd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shortMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

def quadratic (v : Fin 3 → F) : F := v 0 * v 2 + v 1 ^ 2

/-- The original orthogonal form is xy+c^2 with the stated coefficient 2. -/
theorem short_preserves (t : F) (v : Fin 3 → F) :
    quadratic (shortMatrix t *ᵥ v) = quadratic v := by
  simp [quadratic, shortMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The (c,f4) entry detects the actual additive parameter, in every characteristic. -/
theorem short_injective : Function.Injective (shortHom (F := F)) := by
  intro s t h
  have he := congrArg (fun g : SL(3, F) => (g : Matrix (Fin 3) (Fin 3) F) 1 2) h
  change -s.toAdd = -t.toAdd at he
  change s.toAdd = t.toAdd
  exact neg_injective he

/-- In particular the manuscript u(1) has exact order p. -/
theorem short_one_order (p : ℕ) [CharP F p] :
    orderOf (shortHom (Multiplicative.ofAdd (1 : F))) = p := by
  exact (orderOf_injective (shortHom (F := F)) short_injective
    (Multiplicative.ofAdd (1 : F))).trans
      (CharP.eq F (CharP.addOrderOf_one F) (inferInstance : CharP F p))

/-- Positive field automorphisms fix this literal prime-field element. -/
theorem short_one_map (sigma : F ≃+* F) :
    SpecialLinearGroup.map sigma.toRingHom (shortHom (Multiplicative.ofAdd (1 : F))) =
      shortHom (Multiplicative.ofAdd (1 : F)) := by
  apply Subtype.ext
  change (shortMatrix (1 : F)).map sigma = shortMatrix 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shortMatrix, map_ofNat]

/-- Only the constructed one-parameter matrix range is embedded in the original D. -/
theorem original_root_order {D : Type*} [Group D]
    (iota : (shortHom (F := F)).range →* D) (hiota : Function.Injective iota)
    (p : ℕ) [CharP F p] :
    orderOf (iota ((shortHom (F := F)).rangeRestrict
      (Multiplicative.ofAdd (1 : F)))) = p := by
  rw [orderOf_injective iota hiota]
  have h := orderOf_injective (shortHom (F := F)).range.subtype Subtype.val_injective
    ((shortHom (F := F)).rangeRestrict (Multiplicative.ofAdd (1 : F)))
  exact h.symm.trans (short_one_order p)

/-- Its spinor class is trivial since its order divides both p and 2.
The actual spinor map is supplied, but this root-value conclusion is derived. -/
theorem original_root_spinor {D k : Type*} [Group D] [Field k]
    (iota : (shortHom (F := F)).range →* D)
    (theta : D →* SquareClasses k) (p : ℕ) [CharP F p] (hodd : Odd p) :
    theta (iota ((shortHom (F := F)).rangeRestrict
      (Multiplicative.ofAdd (1 : F)))) = 1 := by
  let u := (shortHom (F := F)).rangeRestrict (Multiplicative.ofAdd (1 : F))
  have hu : u ^ p = 1 := by
    apply Subtype.ext
    change (shortHom (Multiplicative.ofAdd (1 : F))) ^ p = 1
    rw [← short_one_order (F := F) p]
    exact pow_orderOf_eq_one _
  have hp : theta (iota u) ^ p = 1 := by rw [← map_pow, ← map_pow, hu, map_one, map_one]
  have htwo : theta (iota u) ^ 2 = 1 := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (powMonoidHom (α := kˣ) 2).range
      (theta (iota u))
    rw [← ha, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  exact (pow_eq_one_iff_of_coprime hodd.coprime_two_right).mp ⟨hp, htwo⟩

end Feit.HigherBSingletonShortRootR54
