import Feit.CenterQuotientAutomorphisms
import Feit.CentralInflationGeometryR11

/-! The original Spin actor is reconstructed from its natural action on the
simple central quotient. Perfectness makes automorphism descent injective;
the published bijection for the actual SO7-by-field quotient actor then
proves the original lifted actor bijective, including q=3. No assertion
that Spin7(3) is a universal cover is used. The inner embedding square and
the SAME original ambient group are preserved. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalNaturalActorR51
open CentralInflationGeometryR11

variable {N S A : Type*} [Group N] [Group S] [Group A] [Group.IsPerfect N]

theorem exists_original_full_actor
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (r : A →* MulAut N) (rS : A →* MulAut S) (hrS : Function.Bijective rS)
    (hsquare : ∀ a n, pi (r a n) = rS a (pi n))
    (M : Subgroup A) (j : N →* A) (hj : j.range = M)
    (hinner : ∀ n, r (j n) = MulAut.conj n) :
    ∃ e : A ≃* (⊤ : Subgroup (MulAut N)),
      M.map e.toMonoidHom = innerSubgroup (⊤ : Subgroup (MulAut N))
        (fun n => Subgroup.mem_top (MulAut.conj n)) ∧
      ∀ n, e (j n) = innerMap (⊤ : Subgroup (MulAut N))
        (fun n => Subgroup.mem_top (MulAut.conj n)) n := by
  let desc := CenterQuotientAutomorphisms.automorphismHom pi hpi hker
  have hdesc (a : A) : desc (r a) = rS a := by
    apply MulEquiv.ext
    intro s
    obtain ⟨n, rfl⟩ := hpi s
    exact (CenterQuotientAutomorphisms.automorphismHom_projection pi hpi hker (r a) n).trans
      (hsquare a n)
  have hr : Function.Bijective r := by
    constructor
    · intro a b he
      apply hrS.injective
      rw [← hdesc a, ← hdesc b, he]
    · intro beta
      obtain ⟨a, ha⟩ := hrS.surjective (desc beta)
      refine ⟨a, ?_⟩
      apply CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
      exact (hdesc a).trans ha
  let e : A ≃* (⊤ : Subgroup (MulAut N)) :=
    (MulEquiv.ofBijective r hr).trans Subgroup.topEquiv.symm
  have hp (n : N) : e (j n) = innerMap (⊤ : Subgroup (MulAut N))
      (fun n => Subgroup.mem_top (MulAut.conj n)) n := by
    apply Subtype.ext
    exact hinner n
  refine ⟨e, ?_, hp⟩
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hj] at hx
    obtain ⟨n, rfl⟩ := hx
    exact ⟨n, (hp n).symm⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨j n, ?_, hp n⟩
    rw [← hj]
    exact ⟨n, rfl⟩

end Feit.B3MixedOriginalNaturalActorR51
