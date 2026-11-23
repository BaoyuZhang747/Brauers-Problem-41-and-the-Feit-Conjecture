import Feit.ConductorWidthUnitaryChart

/-! A concrete count of nonzero isotropic vectors for the reversing
Hermitian form, using its affine chart and its single point at infinity. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def hermitianValue (v : Fin 3 → QuadraticField q) : QuadraticField q :=
  frob q (v 0) * v 2 + frob q (v 1) * v 1 + frob q (v 2) * v 0

def IsotropicVector := {v : Fin 3 → QuadraticField q // v ≠ 0 ∧ hermitianValue q v = 0}

def infinityVector (s : (QuadraticField q)ˣ) : IsotropicVector q :=
  ⟨![s.val, 0, 0], by
    constructor
    · intro h
      exact s.ne_zero (by simpa using congrFun h 0)
    · simp [hermitianValue, -sigma_apply]⟩

def chartVector (s : (QuadraticField q)ˣ) (p : AffineChart q) : IsotropicVector q :=
  ⟨![s.val * p.val.2, s.val * p.val.1, s.val], by
    constructor
    · intro h
      exact s.ne_zero (by simpa using congrFun h 2)
    · simp only [hermitianValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_mul]
      linear_combination (frob q s.val * s.val) * p.property⟩

def isotropicChartMap : (QuadraticField q)ˣ ⊕ ((QuadraticField q)ˣ × AffineChart q) →
    IsotropicVector q := Sum.elim (infinityVector q) (fun p => chartVector q p.1 p.2)

theorem isotropicChartMap_injective : Function.Injective (isotropicChartMap q) := by
  intro a b h
  rcases a with s | ⟨s, p⟩ <;> rcases b with t | ⟨t, r⟩
  · congr 1
    apply Units.ext
    exact congrArg (fun v : IsotropicVector q => v.val 0) h
  · have hz : (0 : QuadraticField q) = t.val :=
      congrArg (fun v : IsotropicVector q => v.val 2) h
    exact False.elim (t.ne_zero hz.symm)
  · have hz : s.val = (0 : QuadraticField q) :=
      congrArg (fun v : IsotropicVector q => v.val 2) h
    exact False.elim (s.ne_zero hz)
  · have hs : s = t := Units.ext (congrArg (fun v : IsotropicVector q => v.val 2) h)
    subst t
    have h0 : s.val * p.val.2 = s.val * r.val.2 :=
      congrArg (fun v : IsotropicVector q => v.val 0) h
    have h1 : s.val * p.val.1 = s.val * r.val.1 :=
      congrArg (fun v : IsotropicVector q => v.val 1) h
    have hp : p = r := Subtype.ext (Prod.ext
      (mul_left_cancel₀ s.ne_zero h1) (mul_left_cancel₀ s.ne_zero h0))
    subst r
    rfl

theorem isotropicChartMap_surjective : Function.Surjective (isotropicChartMap q) := by
  intro v
  by_cases hz : v.val 2 = 0
  · have hy : v.val 1 = 0 := by
      have hv := v.property.2
      simp only [hermitianValue, hz, mul_zero, map_zero, zero_mul, zero_add, add_zero] at hv
      rcases mul_eq_zero.mp hv with h | h
      · exact (frob q).injective (h.trans (map_zero (frob q)).symm)
      · exact h
    have hx : v.val 0 ≠ 0 := by
      intro hx
      apply v.property.1
      funext i
      fin_cases i <;> simp [hx, hy, hz]
    refine ⟨Sum.inl (Units.mk0 (v.val 0) hx), ?_⟩
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [isotropicChartMap, infinityVector, hy, hz]
  · let p : AffineChart q := ⟨(v.val 1 / v.val 2, v.val 0 / v.val 2), by
      simp only [map_div₀]
      have hf : frob q (v.val 2) ≠ 0 := (map_ne_zero (frob q)).mpr hz
      field_simp [hz, hf]
      have hv := v.property.2
      change frob q (v.val 0) * v.val 2 + frob q (v.val 1) * v.val 1 +
        frob q (v.val 2) * v.val 0 = 0 at hv
      linear_combination hv⟩
    refine ⟨Sum.inr (Units.mk0 (v.val 2) hz, p), ?_⟩
    apply Subtype.ext
    change ![v.val 2 * (v.val 0 / v.val 2), v.val 2 * (v.val 1 / v.val 2),
      v.val 2] = v.val
    funext i
    fin_cases i <;> simp [hz, mul_div_cancel₀]

def isotropicChartEquiv :
    (QuadraticField q)ˣ ⊕ ((QuadraticField q)ˣ × AffineChart q) ≃ IsotropicVector q :=
  Equiv.ofBijective (isotropicChartMap q)
    ⟨isotropicChartMap_injective q, isotropicChartMap_surjective q⟩

theorem isotropicVector_card (hq : Admissible q) :
    Nat.card (IsotropicVector q) = (q ^ 2 - 1) * (q ^ 3 + 1) := by
  letI : Finite (AffineChart q) := Finite.of_equiv (H q) (chartEquiv q hq)
  rw [← Nat.card_congr (isotropicChartEquiv q), Nat.card_sum, Nat.card_prod,
    affineChart_card q hq, Nat.card_units]
  have hc : Nat.card (QuadraticField q) = q ^ 2 := by
    rw [QuadraticFiniteFieldTraceOneR2.card_eq (ZMod q) (QuadraticField q)
      (quadratic_degree q), Nat.card_zmod]
  rw [hc]
  ring

end Feit.ConductorWidthUnitaryHeisenberg
