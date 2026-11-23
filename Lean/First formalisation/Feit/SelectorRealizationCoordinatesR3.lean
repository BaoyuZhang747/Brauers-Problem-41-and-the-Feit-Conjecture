import Feit.MatchedRealizationOriginalCoordinatesR2
import Feit.SelectorStabilizerGeometryR2

/-! Exact source-coordinate transport for a selector realization. Equality of
the actual character values under a group isomorphism identifies the entire
automorphism stabilizer; the existing originalCoordinates construction then
retains the same finite cover, lower subgroup, coefficient representations,
scalar character and common returns. No source conclusion is assumed.
-/

noncomputable section
namespace Feit.SelectorRealizationCoordinatesR3
open SelectorStabilizerGeometryR2

variable {T U : Type} [Group T] [Group U]
    (e : T ≃* U) (χ : Irr T) (ψ : Irr U)
    (hχ : ∀ t, χ t = ψ (e t))

include hχ in
theorem automorphisms_map :
    (automorphisms χ).map (MulAut.congr e).toMonoidHom = automorphisms ψ := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    apply (Irr.automorphism_eq_self_iff _ ψ).mpr
    intro u
    obtain ⟨t, rfl⟩ := e.surjective u
    change ψ (e (b (e.symm (e t)))) = ψ (e t)
    rw [e.symm_apply_apply, ← hχ, ← hχ]
    exact (Irr.automorphism_eq_self_iff b χ).mp hb t
  · intro ha
    refine ⟨(MulAut.congr e).symm a, ?_, (MulAut.congr e).apply_symm_apply a⟩
    apply (Irr.automorphism_eq_self_iff _ χ).mpr
    intro t
    rw [hχ, hχ]
    change ψ (e (e.symm (a (e t)))) = ψ (e t)
    rw [e.apply_symm_apply]
    exact (Irr.automorphism_eq_self_iff a ψ).mp ha (e t)

def transport (P : CyclotomicMatchedPairRealization T χ.realization (automorphisms χ)) :
    CyclotomicMatchedPairRealization U ψ.realization (automorphisms ψ) :=
  P.originalCoordinates e ψ.realization (automorphisms ψ)
    (fun t => by simpa only [Irr.realization_character] using hχ t)
    (automorphisms_map e χ ψ hχ)

variable (P : CyclotomicMatchedPairRealization T χ.realization (automorphisms χ))

@[simp] theorem transport_alpha : (transport e χ ψ hχ P).pair.alpha = P.pair.alpha := rfl

@[simp] theorem transport_upper : (transport e χ ψ hχ P).pair.upper = P.pair.upper := rfl

@[simp] theorem transport_lower : (transport e χ ψ hχ P).pair.lower = P.pair.lower := rfl

@[simp] theorem transport_normalEquiv (n : P.normal) :
    (transport e χ ψ hχ P).normalEquiv n = e (P.normalEquiv n) := rfl

theorem transport_action_range : (transport e χ ψ hχ P).action.range = automorphisms ψ :=
  (transport e χ ψ hχ P).action_range

end Feit.SelectorRealizationCoordinatesR3
