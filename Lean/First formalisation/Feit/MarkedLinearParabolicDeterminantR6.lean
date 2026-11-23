import Feit.MarkedLinearParabolicGeometryR6

/-! The determinant quotient for the actual marked linear Levi.  A single
diagonal entry in X₀ supplies every determinant, also when the middle is empty.
This proves the GL=SL L factorization without a character-theoretic input. -/

noncomputable section
namespace Feit.MarkedLinearParabolicDeterminantR6

open Matrix MarkedLinearParabolicGeometryR6

variable (K : Type*) [Field K] (l v : ℕ)

def outsideUnit (hl : 0 < l) (u : Kˣ) : ambient K l v where
  val := Matrix.diagonal (fun j => if j = Sum.inl (⟨0, hl⟩ : Fin l) then (u : K) else 1)
  inv := Matrix.diagonal (fun j => if j = Sum.inl (⟨0, hl⟩ : Fin l) then (u⁻¹ : Kˣ).val else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext j
    split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext j
    split_ifs <;> simp

theorem outsideUnit_mem_levi (hl : 0 < l) (u : Kˣ) :
    outsideUnit K l v hl u ∈ levi K l v := by
  constructor <;> exact Matrix.blockTriangular_diagonal _

@[simp] theorem outsideUnit_det (hl : 0 < l) (u : Kˣ) :
    Matrix.GeneralLinearGroup.det (outsideUnit K l v hl u) = u := by
  ext
  simp [outsideUnit, Matrix.GeneralLinearGroup.det]

def leviDet : levi K l v →* Kˣ :=
  Matrix.GeneralLinearGroup.det.comp (levi K l v).subtype

@[simp] theorem leviDet_apply (g : levi K l v) :
    leviDet K l v g = Matrix.GeneralLinearGroup.det g.val := rfl

theorem leviDet_surjective (hl : 0 < l) : Function.Surjective (leviDet K l v) := by
  intro u
  exact ⟨⟨outsideUnit K l v hl u, outsideUnit_mem_levi K l v hl u⟩,
    outsideUnit_det K l v hl u⟩

/-- The literal intersection L∩SL, viewed inside L. -/
def leviSpecial : Subgroup (levi K l v) := (leviDet K l v).ker

theorem mem_leviSpecial_iff (g : levi K l v) :
    g ∈ leviSpecial K l v ↔
      g.val ∈ GeneralLinearDeterminantQuotientR3.specialImage K (Index l v) := by
  rw [← GeneralLinearDeterminantQuotientR3.determinant_ker]
  rfl

instance leviSpecial_normal : (leviSpecial K l v).Normal := by
  unfold leviSpecial
  infer_instance

def quotientEquiv (hl : 0 < l) : (levi K l v) ⧸ leviSpecial K l v ≃* Kˣ :=
  QuotientGroup.quotientKerEquivOfSurjective (leviDet K l v) (leviDet_surjective K l v hl)

@[simp] theorem quotientEquiv_mk (hl : 0 < l) (g : levi K l v) :
    quotientEquiv K l v hl (QuotientGroup.mk' (leviSpecial K l v) g) =
      Matrix.GeneralLinearGroup.det g.val := rfl

theorem exists_specialLinear_levi_factor (hl : 0 < l) (g : ambient K l v) :
    ∃ (s : Matrix.SpecialLinearGroup (Index l v) K) (t : levi K l v),
      g = Matrix.SpecialLinearGroup.toGL s * t.val := by
  obtain ⟨t, ht⟩ := leviDet_surjective K l v hl (Matrix.GeneralLinearGroup.det g)
  have ht' : Matrix.GeneralLinearGroup.det t.val = Matrix.GeneralLinearGroup.det g := ht
  let z := g * t.val⁻¹
  have hz : Matrix.GeneralLinearGroup.det z = 1 := by
    change Matrix.GeneralLinearGroup.det (g * t.val⁻¹) = 1
    rw [map_mul, map_inv, ht', mul_inv_cancel]
  let s : Matrix.SpecialLinearGroup (Index l v) K := ⟨z.val, congrArg Units.val hz⟩
  have hs : Matrix.SpecialLinearGroup.toGL s = z := Units.ext rfl
  refine ⟨s, t, ?_⟩
  rw [hs]
  change g = (g * t.val⁻¹) * t.val
  group

theorem exists_specialLinear_parabolic_factor (hl : 0 < l) (g : ambient K l v) :
    ∃ (s : Matrix.SpecialLinearGroup (Index l v) K) (t : parabolic K l v),
      g = Matrix.SpecialLinearGroup.toGL s * t.val := by
  obtain ⟨s, t, ht⟩ := exists_specialLinear_levi_factor K l v hl g
  exact ⟨s, ⟨t.val, levi_le_parabolic K l v t.property⟩, ht⟩

def specialParabolic : Subgroup (Matrix.SpecialLinearGroup (Index l v) K) :=
  (parabolic K l v).comap Matrix.SpecialLinearGroup.toGL

def specialLevi : Subgroup (Matrix.SpecialLinearGroup (Index l v) K) :=
  (levi K l v).comap Matrix.SpecialLinearGroup.toGL

@[simp] theorem mem_specialParabolic (s : Matrix.SpecialLinearGroup (Index l v) K) :
    s ∈ specialParabolic K l v ↔ Matrix.SpecialLinearGroup.toGL s ∈ parabolic K l v := Iff.rfl

@[simp] theorem mem_specialLevi (s : Matrix.SpecialLinearGroup (Index l v) K) :
    s ∈ specialLevi K l v ↔ Matrix.SpecialLinearGroup.toGL s ∈ levi K l v := Iff.rfl

end Feit.MarkedLinearParabolicDeterminantR6
