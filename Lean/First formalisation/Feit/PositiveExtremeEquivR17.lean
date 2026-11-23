import Feit.PositiveExtremeRayR17

/-! A linear equivalence transports genuine finite-combination extreme rays.
For a finite positive set, forward preservation already gives permutation. -/
noncomputable section
open scoped BigOperators
namespace Feit.PositiveExtremeEquivR17
open PositiveExtremeRayR17

variable {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

theorem image_eq_of_mapsTo (e : V ≃ₗ[ℚ] V) (S : Set V) (hfin : S.Finite)
    (hm : Set.MapsTo e S S) : e '' S = S :=
  ((hfin.injOn_iff_bijOn_of_mapsTo hm).mp e.injective.injOn).image_eq

theorem extreme_map (e : V ≃ₗ[ℚ] W) {S : Set V} {T : Set W}
    (he : e '' S = T) {q : V} (hq : ExtremePositiveRay S q) :
    ExtremePositiveRay T (e q) := by
  refine ⟨he ▸ Set.mem_image_of_mem e hq.1, ?_⟩
  intro n v c hv hc hsum i hi
  have hm : ∀ j, e.symm (v j) ∈ S := by
    intro j
    have hj := hv j
    rw [← he] at hj
    obtain ⟨x, hx, heq⟩ := hj
    rw [← heq, LinearEquiv.symm_apply_apply]
    exact hx
  have hs : (∑ j, c j • e.symm (v j)) = q := by
    have hh := congrArg e.symm hsum
    simpa only [map_sum, map_smul, LinearEquiv.symm_apply_apply] using hh
  obtain ⟨s, hspos, hs⟩ := hq.2 n (fun j => e.symm (v j)) c hm hc hs i hi
  refine ⟨s, hspos, ?_⟩
  have hh := congrArg e hs
  simpa only [LinearEquiv.apply_symm_apply, map_smul] using hh

theorem extreme_iff (e : V ≃ₗ[ℚ] W) {S : Set V} {T : Set W}
    (he : e '' S = T) (q : V) :
    ExtremePositiveRay T (e q) ↔ ExtremePositiveRay S q := by
  constructor
  · intro hq
    have hi : e.symm '' T = S := by
      rw [← he, Set.image_image]
      simp only [Function.comp_def, LinearEquiv.symm_apply_apply, Set.image_id']
    simpa only [LinearEquiv.symm_apply_apply] using extreme_map e.symm hi hq
  · exact extreme_map e he

end Feit.PositiveExtremeEquivR17
