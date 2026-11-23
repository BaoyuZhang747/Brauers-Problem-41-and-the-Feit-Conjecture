import Feit.CenteredJordanTangentR3

/-! Surjectivity of the literal tangent action for the centered Jordan datum.
The actual opposite trace pairing exhausts the dual, and its tangent
annihilator has already been proved zero. No density, algebraic-group orbit,
or GGGR comparison premise is introduced. -/

noncomputable section
namespace Feit.CenteredJordanTangentSurjectiveR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2 CenteredJordanTangentR3

variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]
    (lengths : S → ℕ)

theorem adPositive_surjective : Function.Surjective (adPositive (K:=K) lengths) := by
  apply LinearMap.dualMap_injective_iff.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro φ hφ
  let E : grade K (weights lengths) (-2) ≃ₗ[K]
      Module.Dual K (grade K (weights lengths) 2) := by
    simpa only [neg_neg] using! (traceDualEquiv K (weights lengths) (-2 : ℤ))
  obtain ⟨Y, rfl⟩ := E.surjective φ
  have hY : Y = 0 := by
    apply Subtype.ext
    apply tangent_annihilator_eq_zero lengths Y.val Y.property
    intro X
    have hx := congrArg (fun ψ : Module.Dual K (grade K (weights lengths) 0) => ψ X) hφ
    exact hx
  rw [hY, map_zero]

/-- Every degree-two matrix is an actual commutator with a degree-zero matrix. -/
theorem exists_positive_commutator (Z : Matrix (Index lengths) (Index lengths) K)
    (hZ : Z ∈ grade K (weights lengths) 2) :
    ∃ X ∈ grade K (weights lengths) 0, positive lengths * X - X * positive lengths = Z := by
  obtain ⟨X, hX⟩ := adPositive_surjective lengths ⟨Z,hZ⟩
  exact ⟨X.val, X.property, congrArg Subtype.val hX⟩

/-- The usual tangent-to-conjugation orientation has the same full image. -/
theorem exists_conjugation_tangent (Z : Matrix (Index lengths) (Index lengths) K)
    (hZ : Z ∈ grade K (weights lengths) 2) :
    ∃ X ∈ grade K (weights lengths) 0, X * positive lengths - positive lengths * X = Z := by
  obtain ⟨X, hX, hc⟩ := exists_positive_commutator lengths Z hZ
  refine ⟨-X, (grade K (weights lengths) 0).neg_mem hX, ?_⟩
  simpa only [neg_mul, mul_neg, neg_sub_neg] using hc

end Feit.CenteredJordanTangentSurjectiveR3
