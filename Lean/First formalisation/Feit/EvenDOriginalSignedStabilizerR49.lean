import Feit.EvenDOriginalDiagonalLeviR49

/-! The finite spectral deduction in original D1(iii). An odd signed
permutation stabilizing the original diagonal entries must have a 1-entry.
The retained inverse-paired integer weights turn this into a product-sign
contradiction, without reconstructing the orthogonal block centralizer.
The original torus-normalizer correction and its signed-coordinate/Dickson
dictionary are separate source applications; no whole even-D claim. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.EvenDOriginalSignedStabilizerR49
open EvenDOriginalDiagonalLeviR49 EvenDOriginalEigenWeightsR49

theorem odd_signed_fixed_weights_have_zero
    {I : Type*} [Fintype I] (w : I → ℤ) (e : Equiv.Perm I) (flip : I → Bool)
    (hfixed : ∀ i, w (e i)=if flip i then -w i else w i)
    (hodd : (∏ i, (if flip i then -1 else 1 : ℤ)) = -1) :
    ∃ i, w i=0 := by
  classical
  by_contra hn
  have hnonzero : ∀ i, w i≠0 := by simpa only [not_exists] using hn
  have hp : (∏ i, w i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hnonzero i)
  have he : (∏ i, w i) = -(∏ i, w i) := by
    calc
      (∏ i, w i) = ∏ i, w (e i) := (Equiv.prod_comp e w).symm
      _ = ∏ i, ((if flip i then -1 else 1 : ℤ)*w i) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hfixed]
        cases flip i <;> simp
      _ = (∏ i, (if flip i then -1 else 1 : ℤ))*(∏ i, w i) :=
        Finset.prod_mul_distrib
      _ = -(∏ i, w i) := by rw [hodd,neg_one_mul]
  exact hp (by omega)

/-- The SAME original diagonal values, not a newly selected conjugate
parameter, satisfy the required 1-eigenvalue conclusion. -/
theorem original_odd_signed_stabilizer_has_one
    {K I : Type*} [Field K] [CharP K 2] [Fintype I] [Nonempty I]
    (value : I → Kˣ) (e : Equiv.Perm I) (flip : I → Bool)
    (hfixed : ∀ i, value (e i)=if flip i then (value i)⁻¹ else value i)
    (hodd : (∏ i, (if flip i then -1 else 1 : ℤ)) = -1) :
    ∃ i, value i=1 := by
  classical
  by_contra hn
  have hnonone : ∀ i, value i≠1 := by simpa only [not_exists] using hn
  let i0 : I := Classical.choice inferInstance
  obtain ⟨v,hreverse,hzero,_hequal,_hinverse,_hpositive⟩ :=
    original_eigenvalue_weights (fun y : Label value => y.val)
      Subtype.val_injective (inversion value) (fun _ => rfl)
      ⟨coordinate value i0,hnonone i0⟩
  have hweights (i : I) : v (coordinate value (e i))=
      if flip i then -v (coordinate value i) else v (coordinate value i) := by
    cases hf : flip i
    · have hc : coordinate value (e i)=coordinate value i := by
        apply Subtype.ext
        change value (e i)=value i
        simpa only [hf,Bool.false_eq_true,if_false] using hfixed i
      simp only [hc,Bool.false_eq_true,if_false]
    · have hc : coordinate value (e i)=inversion value (coordinate value i) := by
        apply Subtype.ext
        change value (e i)=(value i)⁻¹
        simpa only [hf,if_true] using hfixed i
      simpa only [hc,if_true] using hreverse (coordinate value i)
  obtain ⟨i,hi⟩ := odd_signed_fixed_weights_have_zero
    (fun i => v (coordinate value i)) e flip hweights hodd
  exact hnonone i ((hzero (coordinate value i)).mp hi)

#check odd_signed_fixed_weights_have_zero
#check original_odd_signed_stabilizer_has_one
end Feit.EvenDOriginalSignedStabilizerR49
