import Feit.CenteredInvertibleCentralizerR3
import Feit.WeightedPowerImageR3

/-! Determinant images of the actual invertible degree-zero centralizer.
For lengths k*w_s, with one w_s=1, its image is exactly the kth powers.
This proves the matrix group assertion used before rational orbit counting;
it does not identify any algebraic or rational orbit. -/

noncomputable section
namespace Feit.CenteredCentralizerDeterminantR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2
open CenteredBlockScalarCentralizerR3 CenteredInvertibleCentralizerR3 WeightedPowerImageR3
variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]
variable (lengths : S → ℕ)

def unitDet : (Matrix (Index lengths) (Index lengths) K)ˣ →* Kˣ :=
  Units.map Matrix.detMonoidHom

@[simp] theorem unitDet_val (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    ((unitDet lengths u : Kˣ) : K) = u.val.det := rfl

theorem unitDet_scalarUnitHom (c : S → Kˣ) :
    unitDet lengths (scalarUnitHom lengths c) = weightedProduct lengths c := by
  apply Units.ext
  change (scalarUnit lengths c).val.det = _
  rw [det_scalarUnit]
  simp [weightedProduct]

theorem determinant_image_iff (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (x : Kˣ) :
    (∃ u : (Matrix (Index lengths) (Index lengths) K)ˣ,
      u.val ∈ grade K (weights lengths) 0 ∧
      shiftOperator lengths K * u.val = u.val * shiftOperator lengths K ∧
      unitDet lengths u = x) ↔
    ∃ c : S → Kˣ, weightedProduct lengths c = x := by
  constructor
  · rintro ⟨u,hg,hc,hd⟩
    obtain ⟨c,rfl⟩ := exists_scalar_units lengths hl hp u hg hc
    exact ⟨c,(unitDet_scalarUnitHom lengths c).symm.trans hd⟩
  · rintro ⟨c,hc⟩
    refine ⟨scalarUnitHom lengths c,?_,?_,?_⟩
    · exact blockScalar_mem_grade lengths (fun s => (c s : K))
    · exact blockScalar_commutes lengths (fun s => (c s : K))
    · exact (unitDet_scalarUnitHom lengths c).trans hc

theorem scaled_determinant_image (w : S → ℕ) (k : ℕ)
    (hl : Function.Injective (fun s => k*w s)) (hp : ∀ s, 0 < k*w s)
    (s₀ : S) (hw : w s₀ = 1) (x : Kˣ) :
    (∃ u : (Matrix (Index (fun s => k*w s)) (Index (fun s => k*w s)) K)ˣ,
      u.val ∈ grade K (weights (fun s => k*w s)) 0 ∧
      shiftOperator (fun s => k*w s) K * u.val =
        u.val * shiftOperator (fun s => k*w s) K ∧
      unitDet (fun s => k*w s) u = x) ↔ ∃ y : Kˣ, y^k = x := by
  rw [determinant_image_iff _ hl hp]
  exact exists_iff_power w k s₀ hw x

theorem determinant_surjective_of_length_one (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1) (x : Kˣ) :
    ∃ u : (Matrix (Index lengths) (Index lengths) K)ˣ,
      u.val ∈ grade K (weights lengths) 0 ∧
      shiftOperator lengths K * u.val = u.val * shiftOperator lengths K ∧
      unitDet lengths u = x := by
  rw [determinant_image_iff _ hl hp]
  exact exists_unweighted lengths s₀ h₀ x

end Feit.CenteredCentralizerDeterminantR3
