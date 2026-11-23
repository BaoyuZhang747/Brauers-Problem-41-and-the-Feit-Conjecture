import Feit.TrialityLiteralWeylQuotientR57

/-! Derive the original F-normalizer and quotient-action diagram from the
SAME pinned section and stable torus. No arbitrary quotient diagram or
finite-normalizer identification is assumed. Algebraic pinning/Bruhat and
character interpretations remain original inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityPinnedQuotientActionR57
open TrialityLiteralWeylQuotientR57
variable {A : Type*} [Group A] (T : Subgroup A)
  (F : A →* A) (a : Equiv.Perm (Weyl T))
  (lift : Weyl T → Subgroup.normalizer (T : Set A))
  (hlift : ∀ w, quotientMap T (lift w) = w)
  (hFT : ∀ t ∈ T, F t ∈ T)
  (hF_lift : ∀ w, F (lift w : A) = (lift (a w) : A))

include hlift in
/-- The actual normalizer element differs from its SAME pinned section
by an element of the given torus. -/
theorem defect_mem (n : Subgroup.normalizer (T : Set A)) :
    (n : A) * (lift (quotientMap T n) : A)⁻¹ ∈ T := by
  have hq : quotientMap T (n * (lift (quotientMap T n))⁻¹) = 1 := by
    rw [map_mul, map_inv, hlift, mul_inv_cancel]
  exact (QuotientGroup.eq_one_iff (n * (lift (quotientMap T n))⁻¹)).mp hq

include hlift hFT hF_lift in
/-- F preserves the SAME ambient normalizer because it preserves T and
has the prescribed action on every pinned representative. -/
theorem normalizer_stable :
    ∀ n ∈ Subgroup.normalizer (T : Set A), F n ∈ Subgroup.normalizer (T : Set A) := by
  intro n hn
  let z : Subgroup.normalizer (T : Set A) := ⟨n, hn⟩
  have ht := hFT _ (defect_mem T lift hlift z)
  change F (n * (lift (quotientMap T z) : A)⁻¹) ∈ T at ht
  rw [map_mul, map_inv, hF_lift] at ht
  have hN := (Subgroup.normalizer (T : Set A)).mul_mem (T.le_normalizer ht)
    (lift (a (quotientMap T z))).property
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hN

/-- The actual quotient diagram follows on every element, rather than
being retained as an independent original input. -/
theorem quotient_image (n : Subgroup.normalizer (T : Set A)) :
    quotientMap T ⟨F (n : A), normalizer_stable T F a lift hlift hFT hF_lift n n.property⟩ =
      a (quotientMap T n) := by
  have ht := hFT _ (defect_mem T lift hlift n)
  change F ((n : A) * (lift (quotientMap T n) : A)⁻¹) ∈ T at ht
  rw [map_mul, map_inv, hF_lift] at ht
  let d : Subgroup.normalizer (T : Set A) :=
    ⟨F (n : A) * (lift (a (quotientMap T n)) : A)⁻¹, T.le_normalizer ht⟩
  have hd : quotientMap T d = 1 := (QuotientGroup.eq_one_iff d).mpr ht
  have he : (⟨F (n : A), normalizer_stable T F a lift hlift hFT hF_lift n n.property⟩ :
      Subgroup.normalizer (T : Set A)) = d * lift (a (quotientMap T n)) := by
    apply Subtype.ext
    change F (n : A) =
      (F (n : A) * (lift (a (quotientMap T n)) : A)⁻¹) * (lift (a (quotientMap T n)) : A)
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [he, map_mul, hd, one_mul, hlift]

/-- The F-action on the pinning is itself derived from the original
prime-field and graph actions, for every Weyl element and every iterate. -/
theorem pinned_image (sigma gamma : A →* A) (f : ℕ)
    (hF : ∀ x, F x = gamma (sigma^[f] x))
    (hprime : ∀ w, sigma (lift w : A) = (lift w : A))
    (hgraph : ∀ w, gamma (lift w : A) = (lift (a w) : A)) (w : Weyl T) :
    F (lift w : A) = (lift (a w) : A) := by
  rw [hF, Function.iterate_fixed (hprime w) f, hgraph]

end Feit.TrialityPinnedQuotientActionR57
