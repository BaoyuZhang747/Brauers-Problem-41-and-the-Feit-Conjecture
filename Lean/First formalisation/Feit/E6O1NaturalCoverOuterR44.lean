import Feit.CenterQuotientAutomorphisms

/-! Bind the natural outer-action dictionary to the ORIGINAL perfect N.
The cited classification is on S=N/Z(N). The actual pinned regular/outer
actions lift to N and commute with its actual projection. Existing faithful
automorphism descent for perfect groups then derives the kernel and outer
generation on Aut(N). No universal-cover hypothesis, character inflation or
central-triviality is required, and GLS is not misquoted as the already
assembled original Aut(N) dictionary.
-/

noncomputable section
set_option Elab.async false
namespace Feit.E6O1NaturalCoverOuterR44

variable {N S V E O : Type} [Group N] [Group S] [Group V] [Group E] [Group O]
  [Group.IsPerfect N]
  (q : N →* S) (hq : Function.Surjective q) (hqker : q.ker = Subgroup.center N)

local notation "desc" => CenterQuotientAutomorphisms.automorphismHom q hq hqker

theorem descent_lift {T : Type} [Group T] (a : T →* MulAut N) (aS : T →* MulAut S)
    (ha : ∀ t n, q (a t n) = aS t (q n)) :
    (CenterQuotientAutomorphisms.automorphismHom q hq hqker).comp a = aS := by
  ext t s
  obtain ⟨n, rfl⟩ := hq s
  change CenterQuotientAutomorphisms.automorphismHom q hq hqker (a t) (q n) = aS t (q n)
  rw [CenterQuotientAutomorphisms.automorphismHom_projection, ha]

variable (c : V →* MulAut N) (cS : V →* MulAut S)
  (b : E →* MulAut N) (bS : E →* MulAut S)
  (hc : ∀ v n, q (c v n) = cS v (q n))
  (hb : ∀ e n, q (b e n) = bS e (q n))
  (piS : MulAut S →* O)

def outerProjection : MulAut N →* O := piS.comp desc

include hc in
theorem regular_projection (v : V) :
    outerProjection q hq hqker piS (c v) = piS (cS v) := by
  have he := DFunLike.congr_fun (descent_lift q hq hqker c cS hc) v
  exact congrArg piS he

include hb in
theorem outer_lift_projection :
    (outerProjection q hq hqker piS).comp b = piS.comp bS := by
  ext e
  exact congrArg piS (DFunLike.congr_fun (descent_lift q hq hqker b bS hb) e)

include hc in
/-- The original Aut(N) kernel is derived from the published Aut(S) kernel. -/
theorem regular_kernel (hker : piS.ker = cS.range) :
    (outerProjection q hq hqker piS).ker = c.range := by
  ext a
  constructor
  · intro ha
    have hm : desc a ∈ cS.range := by
      rw [← hker]
      exact ha
    obtain ⟨v, hv⟩ := hm
    refine ⟨v, ?_⟩
    apply CenterQuotientAutomorphisms.automorphismHom_injective q hq hqker
    have he := DFunLike.congr_fun (descent_lift q hq hqker c cS hc) v
    exact he.trans hv
  · rintro ⟨v, rfl⟩
    change outerProjection q hq hqker piS (c v) = 1
    rw [regular_projection q hq hqker c cS hc piS]
    have hm : cS v ∈ piS.ker := by
      rw [hker]
      exact ⟨v, rfl⟩
    exact hm

include hb in
theorem outer_surjective (hsurj : Function.Surjective (piS.comp bS)) :
    Function.Surjective ((outerProjection q hq hqker piS).comp b) := by
  rw [outer_lift_projection q hq hqker b bS hb piS]
  exact hsurj

include hb in
theorem outer_injective (hfaith : Function.Injective (piS.comp bS)) :
    Function.Injective ((outerProjection q hq hqker piS).comp b) := by
  rw [outer_lift_projection q hq hqker b bS hb piS]
  exact hfaith

include hc in
theorem regular_outer_trivial (hker : piS.ker = cS.range) (v : V) :
    outerProjection q hq hqker piS (c v) = 1 := by
  have hm : c v ∈ (outerProjection q hq hqker piS).ker := by
    rw [regular_kernel q hq hqker c cS hc piS hker]
    exact ⟨v, rfl⟩
  exact hm

end Feit.E6O1NaturalCoverOuterR44
