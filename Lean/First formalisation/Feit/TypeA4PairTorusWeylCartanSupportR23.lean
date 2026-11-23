import Feit.TypeA4PairTorusWeylSubgroupR23
import Feit.TypeA4PairWeylUnitPowersR21

/-! Every member of the original torus-Weyl matrix subgroup preserves the
original Cartan coordinate subspace. The inverse condition is derived from
the same generators, with no root-label or group-identification premise. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusWeylCartanSupportR23
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootColumnsR21 TypeA4PairSignedWeylActionR21
open TypeA4PairWeylUnitPowersR21 TypeA4PairTorusMatricesR21
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairTorusWeylSubgroupR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def HasCartanSupport (u : (Matrix Index Index k)ˣ) : Prop :=
  ∀ (r : Root) (i : Fin 8), u.val (.inr r) (.inl i) = 0

theorem hasCartanSupport_one : HasCartanSupport k 1 := by
  intro r i
  exact Matrix.one_apply_ne (by intro h; cases h)

theorem hasCartanSupport_mul (u v : (Matrix Index Index k)ˣ)
    (hu : HasCartanSupport k u) (hv : HasCartanSupport k v) :
    HasCartanSupport k (u * v) := by
  intro r i
  change (u.val * v.val) (.inr r) (.inl i) = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a ha
  rcases a with j | s
  · rw [hu r j, zero_mul]
  · rw [hv s i, mul_zero]

theorem hasCartanSupport_pow (u : (Matrix Index Index k)ˣ)
    (hu : HasCartanSupport k u) (n : ℕ) : HasCartanSupport k (u ^ n) := by
  induction n with
  | zero => exact hasCartanSupport_one k
  | succ n ih =>
    rw [pow_succ]
    exact hasCartanSupport_mul k _ _ ih hu

theorem hasCartanSupport_torus (u : (Matrix Index Index k)ˣ)
    (hu : u ∈ matrixTorus k) : HasCartanSupport k u := by
  obtain ⟨t, rfl⟩ := hu
  intro r i
  change Matrix.diagonal (fun a => (weight k t.toAdd a).val) (.inr r) (.inl i) = 0
  exact Matrix.diagonal_apply_ne _ (by intro h; cases h)

theorem hasCartanSupport_simple (i : Fin 8) :
    HasCartanSupport k (simpleUnit k i) := by
  intro r j
  have h := congrArg (fun v : Index → k => v (.inr r)) (simpleUnit_cartan k i j)
  simpa [cartanVector, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Pi.single_apply] using h

theorem hasCartanSupport_simple_inv (i : Fin 8) :
    HasCartanSupport k (simpleUnit k i)⁻¹ := by
  have h : simpleUnit k i ^ 3 = (simpleUnit k i)⁻¹ :=
    eq_inv_iff_mul_eq_one.mpr (by rw [← pow_succ, simpleUnit_pow_four])
  simpa only [h] using
    hasCartanSupport_pow k (simpleUnit k i) (hasCartanSupport_simple k i) 3

def cartanStabilizer : Subgroup (Matrix Index Index k)ˣ where
  carrier := {u | HasCartanSupport k u ∧ HasCartanSupport k u⁻¹}
  one_mem' := ⟨hasCartanSupport_one k, by simpa using hasCartanSupport_one k⟩
  mul_mem' := by
    intro u v hu hv
    refine ⟨hasCartanSupport_mul k u v hu.1 hv.1, ?_⟩
    simpa only [mul_inv_rev] using hasCartanSupport_mul k v⁻¹ u⁻¹ hv.2 hu.2
  inv_mem' := by
    intro u hu
    exact ⟨hu.2, by simpa only [inv_inv] using hu.1⟩

theorem matrixN_le_cartanStabilizer : matrixN k ≤ cartanStabilizer k := by
  apply sup_le
  · intro u hu
    exact ⟨hasCartanSupport_torus k u hu,
      hasCartanSupport_torus k u⁻¹ ((matrixTorus k).inv_mem hu)⟩
  · apply (Subgroup.closure_le _).mpr
    rintro u ⟨i, rfl⟩
    exact ⟨hasCartanSupport_simple k i, hasCartanSupport_simple_inv k i⟩

theorem matrixN_cartan_entry (u : (Matrix Index Index k)ˣ) (hu : u ∈ matrixN k)
    (r : Root) (i : Fin 8) : u.val (.inr r) (.inl i) = 0 :=
  (matrixN_le_cartanStabilizer k hu).1 r i

end Feit.TypeA4PairTorusWeylCartanSupportR23
