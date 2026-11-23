import Feit.TwoConstituentSpectrumR16

/-! A nonzero trace-zero commuting operator on two distinct irreducible
constituents of unequal ordered degrees has a nonzero rescaling satisfying
the positive Hecke quadratic. The parameter is their actual degree ratio. -/
noncomputable section
open scoped Classical
namespace Feit.TwoConstituentQuadraticR16
open Representation TwoConstituentSpectrumR16

variable {G V W Z : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
  (τ : Representation ℂ G Z) [IsIrreducible σ] [IsIrreducible τ]

theorem exists_positive_rescaling (hne : σ.character ≠ τ.character)
    (hchar : ρ.character = fun g => σ.character g + τ.character g)
    (hdeg : Module.finrank ℂ W < Module.finrank ℂ Z)
    (A : IntertwiningMap ρ ρ) (hA : A.toLinearMap ≠ 0)
    (htrace : LinearMap.trace ℂ V A.toLinearMap = 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      (1 : ℚ) < (Module.finrank ℂ Z : ℚ) / (Module.finrank ℂ W : ℚ) ∧
      (c • A.toLinearMap) ^ 2 =
        ((Module.finrank ℂ Z : ℂ) / (Module.finrank ℂ W : ℂ) - 1) •
          (c • A.toLinearMap) +
        ((Module.finrank ℂ Z : ℂ) / (Module.finrank ℂ W : ℂ)) •
          (1 : Module.End ℂ V) := by
  obtain ⟨E, a, b, hvalue, htr⟩ := exists_spectral_scalars ρ σ τ hne hchar A
  letI : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) σ.asModule
  letI : Nontrivial W := σ.asModuleEquiv.symm.nontrivial
  have hd : (Module.finrank ℂ W : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hab : a * (Module.finrank ℂ W : ℂ) + b * (Module.finrank ℂ Z : ℂ) = 0 :=
    htr.symm.trans htrace
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = 0 := (mul_eq_zero.mp (by simpa only [hb, zero_mul, add_zero] using hab)).resolve_right hd
    apply hA
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := E.surjective v
    change A (E (x.1, x.2)) = 0
    calc
      _ = E (0, 0) := by simpa only [ha, hb, zero_smul] using hvalue x.1 x.2
      _ = 0 := map_zero E
  let c : ℂ := -b⁻¹
  let q : ℂ := (Module.finrank ℂ Z : ℂ) / (Module.finrank ℂ W : ℂ)
  have hcb : c * b = -1 := by
    dsimp [c]
    rw [neg_mul, inv_mul_cancel₀ hb]
  have hca : c * a = q := by
    apply (eq_div_iff hd).mpr
    calc
      c * a * (Module.finrank ℂ W : ℂ) = c * (a * (Module.finrank ℂ W : ℂ)) := by ring
      _ = c * (-(b * (Module.finrank ℂ Z : ℂ))) := by
        rw [eq_neg_of_add_eq_zero_left hab]
      _ = -(c * b) * (Module.finrank ℂ Z : ℂ) := by ring
      _ = (Module.finrank ℂ Z : ℂ) := by rw [hcb]; ring
  let B : Module.End ℂ V := c • A.toLinearMap
  have hB (w : W) (z : Z) : B (E (w, z)) = E (q • w, (-1 : ℂ) • z) := by
    change c • A (E (w, z)) = _
    rw [hvalue, ← map_smul]
    change E (c • (a • w), c • (b • z)) = _
    rw [smul_smul, smul_smul, hca, hcb]
  refine ⟨c, neg_ne_zero.mpr (inv_ne_zero hb),
    (one_lt_div (show (0 : ℚ) < (Module.finrank ℂ W : ℚ) from
      Nat.cast_pos.mpr Module.finrank_pos)).mpr (Nat.cast_lt.mpr hdeg), ?_⟩
  change B ^ 2 = (q - 1) • B + q • (1 : Module.End ℂ V)
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := E.surjective v
  change B (B (E x)) = (q - 1) • B (E x) + q • E x
  rw [hB, hB, ← map_smul, ← map_smul, ← map_add]
  apply congrArg E
  apply Prod.ext
  · change q • (q • x.1) = (q - 1) • (q • x.1) + q • x.1
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  · change (-1 : ℂ) • ((-1 : ℂ) • x.2) =
      (q - 1) • ((-1 : ℂ) • x.2) + q • x.2
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring

end Feit.TwoConstituentQuadraticR16
