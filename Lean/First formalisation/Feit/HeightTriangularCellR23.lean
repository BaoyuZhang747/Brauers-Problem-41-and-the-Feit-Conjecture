import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! Opposite strict height supports separate matrix subgroups and make a
literal positive-diagonal-negative product unique. All support statements
concern the original matrix entries. Neither normalization, coverage nor
a triangularizing change of basis is assumed. -/
namespace Feit.HeightTriangularCellR23

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

theorem eq_diagonal (A : Matrix I I R)
    (hA : ∀ a b, a ≠ b → A a b = 0) :
    A = Matrix.diagonal (fun a => A a a) := by
  ext a b
  by_cases hab : a = b
  · subst b
    exact (Matrix.diagonal_apply_eq _ a).symm
  · rw [hA a b hab, Matrix.diagonal_apply_ne _ hab]

theorem mul_diagonal_apply (A B : Matrix I I R)
    (hB : ∀ a b, a ≠ b → B a b = 0) (a b : I) :
    (A * B) a b = A a b * B b b :=
  (congrArg (fun C : Matrix I I R => (A * C) a b) (eq_diagonal B hB)).trans
    (Matrix.mul_diagonal _ A a b)

theorem diagonal_mul_apply (A B : Matrix I I R)
    (hA : ∀ a b, a ≠ b → A a b = 0) (a b : I) :
    (A * B) a b = A a a * B a b :=
  (congrArg (fun C : Matrix I I R => (C * B) a b) (eq_diagonal A hA)).trans
    (Matrix.diagonal_mul _ B a b)

theorem diagonal_conj_preserves (D : Subgroup (Matrix I I R)ˣ)
    (hD : ∀ d ∈ D, ∀ a b, a ≠ b → d.val a b = 0)
    (r : I → I → Prop) (d u : (Matrix I I R)ˣ) (hd : d ∈ D)
    (hu : ∀ a b, r a b → u.val a b = (1 : Matrix I I R) a b) :
    ∀ a b, r a b → (d * u * d⁻¹).val a b = (1 : Matrix I I R) a b := by
  intro a b hab
  change ((d.val * u.val) * (d⁻¹).val) a b = _
  rw [mul_diagonal_apply _ _ (hD _ (D.inv_mem hd)),
    diagonal_mul_apply _ _ (hD d hd), hu a b hab]
  have he := congrArg (fun x : (Matrix I I R)ˣ => x.val a b)
    (show d * 1 * d⁻¹ = 1 by simp)
  change ((d.val * (1 : Matrix I I R)) * (d⁻¹).val) a b = _ at he
  rw [mul_diagonal_apply _ _ (hD _ (D.inv_mem hd)),
    diagonal_mul_apply _ _ (hD d hd)] at he
  exact he

theorem eq_one_of_opposite_support (h : I → ℤ) (u : (Matrix I I R)ˣ)
    (hu : ∀ a b, h a ≤ h b → u.val a b = (1 : Matrix I I R) a b)
    (hv : ∀ a b, h b ≤ h a → u.val a b = (1 : Matrix I I R) a b) : u = 1 := by
  apply Units.ext
  ext a b
  rcases le_total (h a) (h b) with hab | hba
  · exact hu a b hab
  · exact hv a b hba

variable (h : I → ℤ) (P N D : Subgroup (Matrix I I R)ˣ)
  (hP : ∀ u ∈ P, ∀ a b, h a ≤ h b → u.val a b = (1 : Matrix I I R) a b)
  (hN : ∀ u ∈ N, ∀ a b, h b ≤ h a → u.val a b = (1 : Matrix I I R) a b)
  (hD : ∀ d ∈ D, ∀ a b, a ≠ b → d.val a b = 0)

include hP hN in
theorem opposite_disjoint : Disjoint P N := by
  rw [Subgroup.disjoint_def]
  intro u hu hv
  exact eq_one_of_opposite_support h u (hP u hu) (hN u hv)

include hP hD in
theorem diagonal_disjoint : Disjoint P D := by
  rw [Subgroup.disjoint_def]
  intro u hu hd
  apply Units.ext
  ext a b
  change u.val a b = (1 : Matrix I I R) a b
  by_cases hab : a = b
  · subst b
    exact hP u hu a a le_rfl
  · rw [hD u hd a b hab, Matrix.one_apply_ne hab]

include hP hN hD in
theorem mul_diagonal_mul_unique
    (u₁ u₂ d₁ d₂ v₁ v₂ : (Matrix I I R)ˣ)
    (hu₁ : u₁ ∈ P) (hu₂ : u₂ ∈ P) (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D)
    (hv₁ : v₁ ∈ N) (hv₂ : v₂ ∈ N)
    (he : u₁ * d₁ * v₁ = u₂ * d₂ * v₂) :
    u₁ = u₂ ∧ d₁ = d₂ ∧ v₁ = v₂ := by
  have hp := hP (u₂⁻¹ * u₁) (P.mul_mem (P.inv_mem hu₂) hu₁)
  have hn := hN (v₂ * v₁⁻¹) (N.mul_mem hv₂ (N.inv_mem hv₁))
  have hc : (u₂⁻¹ * u₁) * d₁ = d₂ * (v₂ * v₁⁻¹) := by
    calc
      (u₂⁻¹ * u₁) * d₁ = u₂⁻¹ * (u₁ * d₁ * v₁) * v₁⁻¹ := by
        simp [mul_assoc]
      _ = u₂⁻¹ * (u₂ * d₂ * v₂) * v₁⁻¹ := by rw [he]
      _ = d₂ * (v₂ * v₁⁻¹) := by simp [mul_assoc]
  have hd : d₁ = d₂ := by
    apply Units.ext
    ext a b
    by_cases hab : a = b
    · subst b
      have ha := congrArg (fun x : (Matrix I I R)ˣ => x.val a a) hc
      change ((u₂⁻¹ * u₁).val * d₁.val) a a =
        (d₂.val * (v₂ * v₁⁻¹).val) a a at ha
      rw [mul_diagonal_apply _ _ (hD d₁ hd₁),
        diagonal_mul_apply _ _ (hD d₂ hd₂)] at ha
      simpa only [hp a a le_rfl, hn a a le_rfl,
        Matrix.one_apply_eq, one_mul, mul_one] using ha
    · rw [hD d₁ hd₁ a b hab, hD d₂ hd₂ a b hab]
  have hconj : u₂⁻¹ * u₁ = d₂ * (v₂ * v₁⁻¹) * d₂⁻¹ := by
    rw [hd] at hc
    simpa [mul_assoc] using congrArg (fun x => x * d₂⁻¹) hc
  have hpone : u₂⁻¹ * u₁ = 1 := by
    apply eq_one_of_opposite_support h _ hp
    rw [hconj]
    exact diagonal_conj_preserves D hD (fun a b => h b ≤ h a)
      d₂ (v₂ * v₁⁻¹) hd₂ hn
  have hu : u₁ = u₂ := by
    calc
      u₁ = u₂ * (u₂⁻¹ * u₁) := by simp [mul_assoc]
      _ = u₂ := by rw [hpone, mul_one]
  refine ⟨hu, hd, ?_⟩
  rw [hu, hd] at he
  exact mul_left_cancel he

end Feit.HeightTriangularCellR23
