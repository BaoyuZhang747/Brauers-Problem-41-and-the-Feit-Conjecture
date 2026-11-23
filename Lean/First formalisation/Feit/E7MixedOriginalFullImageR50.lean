import Feit.E7MixedOriginalNormalCoordinatesR49
import Feit.E7OrderSixOriginalFullActorR48

/-! The original mixed ambient has full image from the literal inner, positive
field and diagonal actions. The original field/diagonal coordinate dictionary
and published automorphism normal form are precise structural inputs; no
action-image or character-stabilizer outcome is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalFullImageR50
open E7MixedQuotientCocycleR48 E7MixedOriginalNormalCoordinatesR49

variable {D : Type} [Group D] [Finite D] (S : Subgroup D) [Fintype S]
  (f : ℕ) [NeZero f] (act : Cf f →* MulAut D)
  (N : Subgroup (D ⋊[act] Cf f)) [N.Normal]
  (hN : N=S.map (SemidirectProduct.inl : D →* D ⋊[act] Cf f))
  (phi delta : MulAut S)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
  (field : Cf f) (diagonal : D)
  (hfield : ∀ s : S, act field (s : D)=(phi s : D))
  (hdiagonal : ∀ s : S, diagonal*(s : D)*diagonal⁻¹=(delta s : D))

local instance : Finite (D ⋊[act] Cf f) :=
  Finite.of_equiv (D × Cf f) SemidirectProduct.equivProd.symm

include hform hfield hdiagonal in
theorem original_image_top : originalImage S f act N hN=⊤ := by
  rw [← transported_original_action_image S f act N hN]
  apply E7OrderSixOriginalFullActorR48.original_action_top N
    (originalNormalEquiv S f act N hN) phi delta hform
    (SemidirectProduct.inr field) (SemidirectProduct.inl diagonal)
  · intro s
    rw [originalNormalEquiv_val, originalNormalEquiv_val, ← hfield s]
    simpa only [map_inv] using (SemidirectProduct.inl_aut (φ := act) field (s : D))
  · intro s
    rw [originalNormalEquiv_val, originalNormalEquiv_val, ← hdiagonal s]
    simp only [map_mul, map_inv]

set_option pp.maxSteps 20000 in
#check original_image_top
end Feit.E7MixedOriginalFullImageR50
