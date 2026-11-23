import Feit.CenteredBlockScalarCentralizerR3

/-! The literal weighted determinant image for lengths k*w_s when one w_s
is 1. No cyclic-group hypothesis or surjectivity conclusion is supplied.
This applies to products of field units and norm-one units alike. -/

namespace Feit.WeightedPowerImageR3
variable {S A : Type*} [Fintype S] [DecidableEq S] [CommMonoid A]

def weightedProduct (lengths : S → ℕ) (c : S → A) : A :=
  ∏ s, c s ^ lengths s

theorem factor_power (w : S → ℕ) (k : ℕ) (c : S → A) :
    weightedProduct (fun s => k * w s) c = (weightedProduct w c) ^ k := by
  unfold weightedProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro s _
  rw [← pow_mul, Nat.mul_comm]

theorem exists_iff_power (w : S → ℕ) (k : ℕ) (s₀ : S) (hw : w s₀ = 1)
    (x : A) :
    (∃ c : S → A, weightedProduct (fun s => k * w s) c = x) ↔
      ∃ y : A, y ^ k = x := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨weightedProduct w c, (factor_power w k c).symm.trans hc⟩
  · rintro ⟨y,hy⟩
    refine ⟨fun s => if s = s₀ then y else 1, ?_⟩
    rw [weightedProduct, Finset.prod_eq_single s₀]
    · simpa [hw] using hy
    · intro s _ hs
      simp [hs]
    · simp

theorem exists_unweighted (w : S → ℕ) (s₀ : S) (hw : w s₀ = 1) (x : A) :
    ∃ c : S → A, weightedProduct w c = x := by
  simpa using (exists_iff_power w 1 s₀ hw x).mpr ⟨x,by simp⟩

theorem uniform_image (a k : ℕ) (ha : 0 < a) (x : A) :
    (∃ c : Fin a → A, weightedProduct (fun j : Fin a => k * (a-j.val)) c = x) ↔
      ∃ y : A, y ^ k = x := by
  apply exists_iff_power (fun j : Fin a => a-j.val) k ⟨a-1,by omega⟩
  dsimp
  omega

theorem unipotent_surjective (a : ℕ) (ha : 0 < a) (x : A) :
    ∃ c : Fin a → A, weightedProduct (fun j : Fin a => a-j.val) c = x := by
  apply exists_unweighted (fun j : Fin a => a-j.val) ⟨a-1,by omega⟩
  dsimp
  omega

end Feit.WeightedPowerImageR3
