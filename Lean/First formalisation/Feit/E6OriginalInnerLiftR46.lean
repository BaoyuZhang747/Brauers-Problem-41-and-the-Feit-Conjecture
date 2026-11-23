import Feit.E6SameUpperFullActorR44

/-! The natural lift sends the original inner elements to literal inner
automorphisms of the SAME perfect cover. This is the small original-object
identification needed by the parabolic-cover witness, not a new abstract
cover classification result. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalInnerLiftR46

variable {A N : Type} [Group A] [Group N] [Group.IsPerfect N]

theorem original_inner_lift (S : Subgroup A)
    (pi : N →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (j : A →* MulAut S)
    (hconj : ∀ a x, (j a x : A) = a * (x : A) * a⁻¹)
    (lift : A →* MulAut N)
    (hlift : ∀ a n, pi (lift a n) = j a (pi n)) (n : N) :
    lift (pi n : A) = MulAut.conj n := by
  apply CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
  apply MulEquiv.ext
  intro q
  obtain ⟨m,rfl⟩ := hpi q
  rw [CenterQuotientAutomorphisms.automorphismHom_projection,
    CenterQuotientAutomorphisms.automorphismHom_projection, hlift]
  apply Subtype.ext
  simpa only [MulAut.conj_apply, map_mul, map_inv,
    Subgroup.coe_mul, Subgroup.coe_inv] using hconj (pi n : A) (pi m)

end Feit.E6OriginalInnerLiftR46
