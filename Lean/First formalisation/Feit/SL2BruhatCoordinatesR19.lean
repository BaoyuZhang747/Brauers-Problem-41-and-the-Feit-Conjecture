import Feit.MatrixNormCarrier
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Explicit two-dimensional matrix identities over a field.  These statements
make no assumptions about images in a Carter group, rational-point
surjectivity, or preimages of a Borel or torus. -/

noncomputable section
namespace Feit.SL2BruhatCoordinatesR19

open Matrix
open scoped MatrixGroups

variable {k : Type*} [Field k]

def upper (x : k) : SL(2, k) :=
  SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) x

def lower (x : k) : SL(2, k) :=
  SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) x

def upperHom : Multiplicative k →* SL(2, k) :=
  MatrixNormCarrier.unipotentHom

def lowerHom : Multiplicative k →* SL(2, k) where
  toFun x := lower x.toAdd
  map_one' := SpecialLinearGroup.transvection_coeff_zero
    (show (1 : Fin 2) ≠ 0 by decide)
  map_mul' x y := SpecialLinearGroup.transvection_add
    (show (1 : Fin 2) ≠ 0 by decide) x.toAdd y.toAdd

@[simp] theorem lowerHom_apply (x : Multiplicative k) :
    lowerHom x = lower x.toAdd := rfl

@[simp] theorem upper_zero : upper (0 : k) = 1 :=
  SpecialLinearGroup.transvection_coeff_zero (show (0 : Fin 2) ≠ 1 by decide)

def weyl : SL(2, k) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

def diagonal (t : k) (ht : t ≠ 0) : SL(2, k) :=
  SpecialLinearGroup.diag2 t ht

@[simp] theorem upper_coe (x : k) :
    (upper x : Matrix (Fin 2) (Fin 2) k) = !![1, x; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, SpecialLinearGroup.transvection_coe]

@[simp] theorem upperHom_apply (x : Multiplicative k) :
    upperHom x = upper x.toAdd := by
  apply Subtype.ext
  change (!![1, x.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) k) =
    (upper x.toAdd : Matrix (Fin 2) (Fin 2) k)
  exact (upper_coe x.toAdd).symm

@[simp] theorem lower_coe (x : k) :
    (lower x : Matrix (Fin 2) (Fin 2) k) = !![1, 0; x, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, SpecialLinearGroup.transvection_coe]

@[simp] theorem weyl_coe :
    ((weyl : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = !![0, -1; 1, 0] := rfl

@[simp] theorem weyl_inv_coe :
    (((weyl : SL(2, k))⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) =
      !![0, 1; -1, 0] := by
  rw [SpecialLinearGroup.coe_inv, weyl_coe]
  simp

@[simp] theorem diagonal_coe (t : k) (ht : t ≠ 0) :
    (diagonal t ht : Matrix (Fin 2) (Fin 2) k) = !![t, 0; 0, t⁻¹] :=
  SpecialLinearGroup.diag2_coe' ht

theorem diagonal_inv (t : k) (ht : t ≠ 0) :
    (diagonal t ht)⁻¹ = diagonal t⁻¹ (inv_ne_zero ht) :=
  SpecialLinearGroup.diag2_inv t ht

theorem diagonal_upper_coe (t : k) (ht : t ≠ 0) (x : k) :
    ((diagonal t ht * upper x : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) =
      !![t, t * x; 0, t⁻¹] := by
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_fin_two]

theorem upper_left_ne_zero (g : SL(2, k)) (hc : g 1 0 = 0) :
    g 0 0 ≠ 0 := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using g.property
  exact left_ne_zero_of_mul_eq_one hdet

theorem upper_decomposition (g : SL(2, k)) (hc : g 1 0 = 0) :
    g = diagonal (g 0 0) (upper_left_ne_zero g hc) *
      upper (g 0 1 / g 0 0) := by
  have ha := upper_left_ne_zero g hc
  have hdet : g 0 0 * g 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using g.property
  have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  apply Subtype.ext
  change (g : Matrix (Fin 2) (Fin 2) k) =
    ((diagonal (g 0 0) (upper_left_ne_zero g hc) *
      upper (g 0 1 / g 0 0) : SL(2, k)) : Matrix (Fin 2) (Fin 2) k)
  rw [diagonal_upper_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hc, hd, ha, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem eq_diag_of_offdiag_zero (g : SL(2, k))
    (h01 : g 0 1 = 0) (h10 : g 1 0 = 0) :
    g = diagonal (g 0 0) (upper_left_ne_zero g h10) := by
  simpa only [h01, zero_div, upper_zero, mul_one] using upper_decomposition g h10

theorem big_cell_coe (x y t : k) (ht : t ≠ 0) :
    ((upper x * diagonal t ht * weyl * upper y : SL(2, k)) :
      Matrix (Fin 2) (Fin 2) k) =
      !![x * t⁻¹, x * t⁻¹ * y - t; t⁻¹, t⁻¹ * y] := by
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_fin_two, sub_eq_add_neg]

theorem big_cell_decomposition (g : SL(2, k)) (hc : g 1 0 ≠ 0) :
    g = upper (g 0 0 / g 1 0) *
      diagonal (g 1 0)⁻¹ (inv_ne_zero hc) * weyl *
      upper (g 1 1 / g 1 0) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hbc : g 0 0 * g 1 1 - 1 = g 0 1 * g 1 0 := by
    calc
      g 0 0 * g 1 1 - 1 = (1 + g 0 1 * g 1 0) - 1 := by
        rw [sub_eq_iff_eq_add.mp hdet]
      _ = g 0 1 * g 1 0 := by ring
  have hx : g 0 0 / g 1 0 * g 1 0 = g 0 0 :=
    div_mul_cancel₀ _ hc
  have hy : g 1 0 * (g 1 1 / g 1 0) = g 1 1 := by
    calc
      g 1 0 * (g 1 1 / g 1 0) = (g 1 1 / g 1 0) * g 1 0 := mul_comm _ _
      _ = g 1 1 := div_mul_cancel₀ _ hc
  have htop : g 0 0 * (g 1 1 / g 1 0) - (g 1 0)⁻¹ = g 0 1 := by
    calc
      g 0 0 * (g 1 1 / g 1 0) - (g 1 0)⁻¹ =
          (g 0 0 * g 1 1 - 1) / g 1 0 := by ring
      _ = g 0 1 := (div_eq_iff hc).2 hbc
  apply Subtype.ext
  change (g : Matrix (Fin 2) (Fin 2) k) =
    ((upper (g 0 0 / g 1 0) * diagonal (g 1 0)⁻¹ (inv_ne_zero hc) *
      weyl * upper (g 1 1 / g 1 0) : SL(2, k)) : Matrix (Fin 2) (Fin 2) k)
  rw [big_cell_coe]
  simp only [inv_inv]
  rw [hx, hy, htop]
  exact Matrix.eta_fin_two _

theorem weyl_conjugate_coe (g : SL(2, k)) :
    ((weyl * g * weyl⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) =
      !![g 1 1, -(g 1 0); -(g 0 1), g 0 0] := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    weyl_coe, weyl_inv_coe, Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) k)]
  simp [Matrix.mul_fin_two]

theorem weyl_conjugate_lower_left (g : SL(2, k)) :
    (weyl * g * weyl⁻¹ : SL(2, k)) 1 0 = -(g 0 1) := by
  change ((weyl * g * weyl⁻¹ : SL(2, k)) :
    Matrix (Fin 2) (Fin 2) k) 1 0 = _
  rw [weyl_conjugate_coe]
  rfl

theorem weyl_conjugate_upper_right (g : SL(2, k)) :
    (weyl * g * weyl⁻¹ : SL(2, k)) 0 1 = -(g 1 0) := by
  change ((weyl * g * weyl⁻¹ : SL(2, k)) :
    Matrix (Fin 2) (Fin 2) k) 0 1 = _
  rw [weyl_conjugate_coe]
  rfl

theorem weyl_inv_conjugate_coe (g : SL(2, k)) :
    ((weyl⁻¹ * g * weyl : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) =
      !![g 1 1, -(g 1 0); -(g 0 1), g 0 0] := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    weyl_inv_coe, weyl_coe, Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) k)]
  simp [Matrix.mul_fin_two]

theorem weyl_inv_conjugate_lower_left (g : SL(2, k)) :
    (weyl⁻¹ * g * weyl : SL(2, k)) 1 0 = -(g 0 1) := by
  change ((weyl⁻¹ * g * weyl : SL(2, k)) :
    Matrix (Fin 2) (Fin 2) k) 1 0 = _
  rw [weyl_inv_conjugate_coe]
  rfl

theorem weyl_upper_conjugate (x : k) :
    weyl * upper x * weyl⁻¹ = lower (-x) := by
  apply Subtype.ext
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_fin_two]

theorem diagonal_upper_conjugate (t : k) (ht : t ≠ 0) (x : k) :
    diagonal t ht * upper x * (diagonal t ht)⁻¹ = upper (t ^ 2 * x) := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, diagonal_inv, diagonal_coe,
    upper_coe, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ht, pow_two, mul_comm, mul_left_comm, mul_assoc]

theorem diagonal_mem_normalizer_upper_range (t : k) (ht : t ≠ 0) :
    diagonal t ht ∈ Subgroup.normalizer (upperHom (k := k)).range := by
  have hconj (a : k) (ha : a ≠ 0) (g : SL(2, k))
      (hg : g ∈ (upperHom (k := k)).range) :
      diagonal a ha * g * (diagonal a ha)⁻¹ ∈ (upperHom (k := k)).range := by
    obtain ⟨x, rfl⟩ := hg
    refine ⟨Multiplicative.ofAdd (a ^ 2 * x.toAdd), ?_⟩
    simpa only [upperHom_apply, _root_.toAdd_ofAdd] using
      (diagonal_upper_conjugate a ha x.toAdd).symm
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  constructor
  · exact hconj t ht g
  · intro hg
    have hz := hconj t⁻¹ (inv_ne_zero ht) _ hg
    simpa only [← diagonal_inv t ht, inv_inv, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one] using hz

theorem weyl_diagonal_inverse (t : k) (ht : t ≠ 0) :
    weyl * diagonal t ht * weyl⁻¹ = (diagonal t ht)⁻¹ := by
  apply Subtype.ext
  simp [SpecialLinearGroup.coe_mul, diagonal_inv, Matrix.mul_fin_two]

theorem weyl_word :
    (weyl : SL(2, k)) = upper (-1) * lower 1 * upper (-1) := by
  apply Subtype.ext
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_fin_two]

theorem diagonal_word (t : k) (ht : t ≠ 0) :
    diagonal t ht = upper t * lower (-t⁻¹) * upper t * weyl := by
  rw [weyl_word]
  simpa only [diagonal, upper, lower, mul_assoc] using Matrix.diag2_decompose t ht

theorem image_le_of_upper_lower {G : Type*} [Group G]
    (φ : SL(2, k) →* G) (H : Subgroup G)
    (hupper : ∀ x : k, φ (upper x) ∈ H)
    (hlower : ∀ x : k, φ (lower x) ∈ H) :
    φ.range ≤ H := by
  rintro _ ⟨g, rfl⟩
  refine Matrix.SL2.transvection_induction (fun g => φ g ∈ H) ?_ ?_ g
  · intro i j hij x
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hupper x
    · exact hlower x
    · exact (hij rfl).elim
  · intro a b ha hb
    simpa only [map_mul] using H.mul_mem ha hb

end Feit.SL2BruhatCoordinatesR19
