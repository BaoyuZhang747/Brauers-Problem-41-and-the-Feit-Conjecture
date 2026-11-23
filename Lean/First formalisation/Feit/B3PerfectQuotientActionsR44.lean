import Feit.B3PairedStabilizerR44
import Feit.CenterQuotientAutomorphisms

/-! Lift the precise GLS simple-quotient automorphism data to the actual
perfect Spin cover using the retained faithful centre-quotient descent.
No universal-cover hypothesis is needed. The explicit field/diagonal lift
squares and the whole-centre kernel identify the same original automorphisms.
The Aut(N) normal form and outer-field condition are deductions, not GLS
assertions about an arbitrary cover. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3PerfectQuotientActionsR44

variable {N S : Type*} [Group N] [Group S] [Fintype N] [Fintype S]
  [Group.IsPerfect N] (pi : N →* S) (hpi : Function.Surjective pi)
  (hker : pi.ker = Subgroup.center N)

local notation "desc" => CenterQuotientAutomorphisms.automorphismHom pi hpi hker

theorem descent_conjugation (n : N) : desc (MulAut.conj n) = MulAut.conj (pi n) := by
  apply MulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := hpi x
  rw [CenterQuotientAutomorphisms.automorphismHom_projection]
  simp only [MulAut.conj_apply, map_mul, map_inv]

theorem descent_from_square (a : MulAut N) (b : MulAut S)
    (hsquare : ∀ n, pi (a n) = b (pi n)) : desc a = b := by
  apply MulEquiv.ext
  intro x
  obtain ⟨n, rfl⟩ := hpi x
  exact (CenterQuotientAutomorphisms.automorphismHom_projection pi hpi hker a n).trans
    (hsquare n)

variable (phi delta : MulAut N) (phiS deltaS : MulAut S)
  (hfield : ∀ n, pi (phi n) = phiS (pi n))
  (hdiagonal : ∀ n, pi (delta n) = deltaS (pi n))

include hpi hker hfield in
theorem field_order (f : ℕ) (horder : orderOf phiS = f) : orderOf phi = f := by
  have h := orderOf_injective desc
    (CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker) phi
  rw [descent_from_square pi hpi hker phi phiS hfield] at h
  exact h.symm.trans horder

include hpi hker hfield in
theorem field_outer
    (houter : ∀ q : Subgroup.zpowers phiS,
      q.val ∈ (MulAut.conj : S →* MulAut S).range → q = 1) :
    ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1 := by
  intro q hq
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp q.property
  have hqmem : desc q.val ∈ Subgroup.zpowers phiS := by
    rw [← hz, map_zpow, descent_from_square pi hpi hker phi phiS hfield]
    exact Subgroup.zpow_mem_zpowers _ _
  let qS : Subgroup.zpowers phiS := ⟨desc q.val, hqmem⟩
  obtain ⟨n, hn⟩ := hq
  have he : qS = 1 := houter qS ⟨pi n, by
    change MulAut.conj (pi n) = desc q.val
    rw [← descent_conjugation pi hpi hker n, hn]⟩
  apply Subtype.ext
  apply CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
  exact (congrArg Subtype.val he).trans (map_one desc).symm

include hpi hker hfield hdiagonal in
theorem normal_form
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phiS deltaS) :
    B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta := by
  intro alpha
  obtain ⟨s, q, hq⟩ := hform (desc alpha)
  obtain ⟨n, rfl⟩ := hpi s
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp q.property
  let qN : Subgroup.zpowers phi := ⟨phi ^ z, Subgroup.zpow_mem_zpowers _ _⟩
  have hqN : desc qN.val = q.val := by
    change desc (phi ^ z) = q.val
    rw [map_zpow, descent_from_square pi hpi hker phi phiS hfield]
    exact hz
  refine ⟨n, qN, ?_⟩
  rcases hq with hq | hq
  · left
    apply CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
    rw [map_mul, descent_conjugation pi hpi hker, hqN]
    exact hq
  · right
    apply CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
    rw [map_mul, map_mul, descent_conjugation pi hpi hker, hqN,
      descent_from_square pi hpi hker delta deltaS hdiagonal]
    exact hq

end Feit.B3PerfectQuotientActionsR44
