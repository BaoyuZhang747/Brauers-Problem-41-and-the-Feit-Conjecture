import Feit.InvariantProjectiveFactor
import Feit.CentralCocycleExtension

/-! Normalization, cocycle law, and finite-order values of the constructed factor. -/

noncomputable section
namespace Feit.InvariantCharacterIntertwiners
open CyclicIrreducibleExtension

variable {A V : Type*} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
variable (N : Subgroup A) [N.Normal]
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
variable (hinv : ∀ a : A, ∀ n : N,
  ρ.character (conjugationAction N a n) = ρ.character n)

omit [FiniteDimensional ℂ V] in
theorem scalarUnit_injective : Function.Injective (scalarUnit (V := V)) := by
  intro c d h
  apply Units.ext
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply smul_left_injective ℂ hv
  simpa only [scalarUnit_coe, LinearMap.smul_apply, Module.End.one_apply] using
    congrArg (fun t : (Module.End ℂ V)ˣ => (t : Module.End ℂ V) v) h

theorem determinant_scalarUnit (c : ℂˣ) :
    determinant (scalarUnit (V := V) c) = c ^ Module.finrank ℂ V := by
  apply Units.ext
  simp [determinant_coe, scalarUnit_coe, LinearMap.det_smul]

@[simp] theorem factor_one_left (q : A ⧸ N) : factor N ρ hinv 1 q = 1 := by
  apply scalarUnit_injective (V := V)
  apply mul_right_cancel (b := projective N ρ hinv (representative N q))
  simpa using (factor_representatives N ρ hinv 1 q).symm

@[simp] theorem factor_one_right (q : A ⧸ N) : factor N ρ hinv q 1 = 1 := by
  apply scalarUnit_injective (V := V)
  apply mul_right_cancel (b := projective N ρ hinv (representative N q))
  simpa using (factor_representatives N ρ hinv q 1).symm

theorem factor_cocycle_elements (a b c : A) :
    factor N ρ hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) *
      factor N ρ hinv (QuotientGroup.mk' N a * QuotientGroup.mk' N b) (QuotientGroup.mk' N c) =
    factor N ρ hinv (QuotientGroup.mk' N b) (QuotientGroup.mk' N c) *
      factor N ρ hinv (QuotientGroup.mk' N a) (QuotientGroup.mk' N b * QuotientGroup.mk' N c) := by
  apply scalarUnit_injective (V := V)
  apply mul_right_cancel (b := projective N ρ hinv (a * b * c))
  simp only [map_mul]
  calc
    _ = (projective N ρ hinv a * projective N ρ hinv b) * projective N ρ hinv c := by
      rw [mul_assoc, ← map_mul (QuotientGroup.mk' N), ← projective_mul N ρ hinv (a * b) c]
      rw [← mul_assoc, ← projective_mul N ρ hinv a b]
    _ = projective N ρ hinv a * (projective N ρ hinv b * projective N ρ hinv c) := mul_assoc _ _ _
    _ = _ := by
      rw [projective_mul N ρ hinv b c]
      rw [← mul_assoc, ← (scalarUnit_commute
        (factor N ρ hinv (QuotientGroup.mk' N b) (QuotientGroup.mk' N c))
        (projective N ρ hinv a)).eq, mul_assoc]
      rw [projective_mul N ρ hinv a (b * c), map_mul, ← mul_assoc, mul_assoc a b c]

theorem factor_cocycle (q r s : A ⧸ N) :
    factor N ρ hinv q r * factor N ρ hinv (q * r) s =
      factor N ρ hinv r s * factor N ρ hinv q (r * s) := by
  simpa only [representative_quotient] using factor_cocycle_elements N ρ hinv
    (representative N q) (representative N r) (representative N s)

/-- The actual normalized quotient cocycle, derived from invariant irreducibility. -/
def factorCocycle : NormalizedCentralCocycle (A ⧸ N) ℂˣ where
  toFun := factor N ρ hinv
  one_left := factor_one_left N ρ hinv
  one_right := factor_one_right N ρ hinv
  cocycle := factor_cocycle N ρ hinv

@[simp] theorem factorCocycle_apply (q r : A ⧸ N) :
    factorCocycle N ρ hinv q r = factor N ρ hinv q r := rfl

theorem factor_pow_dimension (q r : A ⧸ N) :
    factor N ρ hinv q r ^ Module.finrank ℂ V =
      (determinant (projective N ρ hinv (representative N q * representative N r)))⁻¹ := by
  have h := congrArg determinant (factor_representatives N ρ hinv q r)
  simp only [map_mul, projective_representative, operator_determinant, one_mul,
    determinant_scalarUnit] at h
  exact (eq_inv_iff_mul_eq_one).mpr h.symm

/-- Determinant-one representative choices force every factor value to be a root of unity. -/
theorem factor_isOfFinOrder (q r : A ⧸ N) : IsOfFinOrder (factor N ρ hinv q r) := by
  have hd : IsOfFinOrder
      (determinant (projective N ρ hinv (representative N q * representative N r))) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, orderOf_pos _, projective_determinant_pow N ρ hinv _⟩
  have hp : IsOfFinOrder (factor N ρ hinv q r ^ Module.finrank ℂ V) := by
    rw [factor_pow_dimension N ρ hinv]
    exact hd.inv
  exact hp.of_pow Module.finrank_pos.ne'

end Feit.InvariantCharacterIntertwiners
