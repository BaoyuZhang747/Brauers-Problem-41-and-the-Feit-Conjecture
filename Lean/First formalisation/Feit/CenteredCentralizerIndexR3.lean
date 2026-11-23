import Feit.CenteredCentralizerDeterminantR3
import Feit.CenteredUnitaryDeterminantR3
import Feit.FiniteFieldPowerIndexR3
import Feit.CenteredUnitaryTraceSurjectivityR2

/-! Exact determinant-image subgroups and indices for the actual centered
linear and signed-unitary centralizers. The literal descending staircase has
distinct positive lengths; its actual determinant image is the kth-power
subgroup, of index gcd(k,q-1) or gcd(k,q+1). The unipotent staircase has image
top and index one. These are finite matrix-group facts, with no rational
orbit-count, connectedness or Lang conclusion. -/

noncomputable section
namespace Feit.CenteredCentralizerIndexR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2
open CenteredInvertibleCentralizerR3 CenteredCentralizerDeterminantR3
open CenteredUnitaryScalarCentralizerR3 WeightedPowerImageR3

theorem staircase_positive (k a : ℕ) (hk : 0 < k) :
    ∀ i : Fin a, 0 < UniformStaircaseLengthsR2.lengths k a i := by
  intro i
  exact Nat.mul_pos hk (Nat.sub_pos_of_lt i.isLt)

theorem staircase_injective (k a : ℕ) (hk : 0 < k) :
    Function.Injective (UniformStaircaseLengthsR2.lengths k a) := by
  intro i j hij
  apply Fin.ext
  have he : a - i.val = a - j.val := Nat.eq_of_mul_eq_mul_left hk hij
  omega

section Linear
variable (F : Type*) [Field F] {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ)

/-- Root's actual scalar-unit range, identified below with the complete
invertible grade-zero Jordan centralizer for distinct positive lengths. -/
abbrev linearCentralizer := (scalarUnitHom (K := F) lengths).range

theorem mem_linearCentralizer_iff (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (u : (Matrix (Index lengths) (Index lengths) F)ˣ) :
    u ∈ linearCentralizer F lengths ↔
      u.val ∈ grade F (weights lengths) 0 ∧
      shiftOperator lengths F * u.val = u.val * shiftOperator lengths F :=
  mem_range_iff lengths hl hp u

/-- The literal determinant restricted to that actual subgroup. -/
def linearDeterminant : linearCentralizer F lengths →* Fˣ :=
  (unitDet lengths).comp (linearCentralizer F lengths).subtype

@[simp] theorem linearDeterminant_matrix_value (u : linearCentralizer F lengths) :
    (linearDeterminant F lengths u : F) = u.val.val.det := rfl

theorem linearDeterminant_image_iff (x : Fˣ) :
    x ∈ (linearDeterminant F lengths).range ↔
      ∃ c : S → Fˣ, weightedProduct lengths c = x := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := u.property
    refine ⟨c, ?_⟩
    change unitDet lengths u.val = x at hu
    rw [← hc, unitDet_scalarUnitHom] at hu
    exact hu
  · rintro ⟨c, hc⟩
    refine ⟨⟨scalarUnitHom lengths c, ⟨c, rfl⟩⟩, ?_⟩
    exact (unitDet_scalarUnitHom lengths c).trans hc

/-- The literal source lengths ka,k(a-1),...,k give the exact image subgroup. -/
theorem linear_uniform_image (k a : ℕ) (ha : 0 < a) :
    (linearDeterminant F (UniformStaircaseLengthsR2.lengths k a)).range =
      (powMonoidHom k : Fˣ →* Fˣ).range := by
  ext x
  rw [linearDeterminant_image_iff]
  exact uniform_image a k ha x

/-- For positive k this determinant is on the complete actual centralizer. -/
theorem linear_uniform_centralizer (k a : ℕ) (hk : 0 < k)
    (u : (Matrix (Index (UniformStaircaseLengthsR2.lengths k a))
      (Index (UniformStaircaseLengthsR2.lengths k a)) F)ˣ) :
    u ∈ linearCentralizer F (UniformStaircaseLengthsR2.lengths k a) ↔
      u.val ∈ grade F (weights (UniformStaircaseLengthsR2.lengths k a)) 0 ∧
      shiftOperator (UniformStaircaseLengthsR2.lengths k a) F * u.val =
        u.val * shiftOperator (UniformStaircaseLengthsR2.lengths k a) F :=
  mem_linearCentralizer_iff F _ (staircase_injective k a hk) (staircase_positive k a hk) u

theorem linear_uniform_index [Finite F] (k a : ℕ) (ha : 0 < a) :
    (linearDeterminant F (UniformStaircaseLengthsR2.lengths k a)).range.index =
      Nat.gcd k (Nat.card F - 1) := by
  rw [linear_uniform_image F k a ha]
  exact FiniteFieldPowerIndexR3.units_power_index F k

theorem linear_unipotent_image (a : ℕ) (ha : 0 < a) :
    (linearDeterminant F (UniformStaircaseLengthsR2.lengths 1 a)).range = ⊤ := by
  rw [linear_uniform_image F 1 a ha]
  ext x
  simp

theorem linear_unipotent_index [Finite F] (a : ℕ) (ha : 0 < a) :
    (linearDeterminant F (UniformStaircaseLengthsR2.lengths 1 a)).range.index = 1 := by
  rw [linear_uniform_index F 1 a ha, Nat.gcd_one_left]

end Linear

section Unitary
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

abbrev unitaryDeterminant (k a : ℕ) (hk : 0 < k) :=
  CenteredUnitaryDeterminantR3.determinantHom F K hquad
    (UniformStaircaseLengthsR2.lengths k a) (staircase_positive k a hk)

theorem unitary_uniform_centralizer (k a : ℕ) (hk : 0 < k)
    (u : (Matrix (Index (UniformStaircaseLengthsR2.lengths k a))
      (Index (UniformStaircaseLengthsR2.lengths k a)) K)ˣ) :
    u ∈ unitaryCentralizer F K hquad (UniformStaircaseLengthsR2.lengths k a) ↔
      CenteredUnitaryCayleyR2.IsHUnitary F K hquad
        (UniformStaircaseLengthsR2.lengths k a) u.val ∧
      u.val ∈ grade K (weights (UniformStaircaseLengthsR2.lengths k a)) 0 ∧
      shiftOperator (UniformStaircaseLengthsR2.lengths k a) K * u.val =
        u.val * shiftOperator (UniformStaircaseLengthsR2.lengths k a) K :=
  mem_unitaryCentralizer_iff F K hquad _
    (staircase_injective k a hk) (staircase_positive k a hk) u

theorem unitary_uniform_image (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    (unitaryDeterminant F K hquad k a hk).range =
      (powMonoidHom k : normOneUnits F K hquad →* normOneUnits F K hquad).range := by
  ext x
  change (∃ u, unitaryDeterminant F K hquad k a hk u = x) ↔ _
  rw [CenteredUnitaryDeterminantR3.determinant_image_iff]
  exact uniform_image a k ha x

theorem unitary_uniform_index (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    (unitaryDeterminant F K hquad k a hk).range.index = Nat.gcd k (Nat.card F + 1) := by
  rw [unitary_uniform_image F K hquad k a hk ha]
  exact FiniteFieldPowerIndexR3.normOneUnits_power_index F K hquad k

theorem unitary_unipotent_image (a : ℕ) (ha : 0 < a) :
    (unitaryDeterminant F K hquad 1 a (by decide)).range = ⊤ := by
  rw [unitary_uniform_image F K hquad 1 a (by decide) ha]
  ext x
  simp

theorem unitary_unipotent_index (a : ℕ) (ha : 0 < a) :
    (unitaryDeterminant F K hquad 1 a (by decide)).range.index = 1 := by
  rw [unitary_uniform_index F K hquad 1 a (by decide) ha, Nat.gcd_one_left]

end Unitary
end Feit.CenteredCentralizerIndexR3
