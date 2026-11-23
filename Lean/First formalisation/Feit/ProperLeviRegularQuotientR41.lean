import Feit.RegularSemilinearExtensionR8

/-! The literal pi maps for A0=G0 semidirect E0 and B0=H0 semidirect E0.
The only surjectivity input is the original Lang map H0 -> T. The kernel,
common quotient image and original lower intersection are derived on the
existing semidirect products. No new semidirect construction is introduced. -/
noncomputable section
set_option Elab.async false
namespace Feit.ProperLeviRegularQuotientR41

/-- The original regular quotient and its Levi restriction give exactly
the pi-image/kernel inputs used by the chi/beta stabilizer carrier. -/
theorem original_pi_linkage
    {S G E T : Type} [Group S] [Group G] [Group E] [Group T]
    (j : S →* G) (pi : G →* T) (H0 : Subgroup G)
    (hker : pi.ker = j.range)
    (hLang : Function.Surjective (pi.comp H0.subtype))
    (alpha : E →* MulAut G) (tau : E →* MulAut T)
    (alphaH : E →* MulAut H0)
    (hpi : ∀ e : E, pi.comp (alpha e).toMonoidHom =
      (tau e).toMonoidHom.comp pi)
    (hH : ∀ e : E, H0.subtype.comp (alphaH e).toMonoidHom =
      (alpha e).toMonoidHom.comp H0.subtype) :
    let q : (G ⋊[alpha] E) →* (T ⋊[tau] E) :=
      SemidirectProduct.map pi (MonoidHom.id E) hpi
    let b : (H0 ⋊[alphaH] E) →* (G ⋊[alpha] E) :=
      SemidirectProduct.map H0.subtype (MonoidHom.id E) hH
    let jA : S →* (G ⋊[alpha] E) := RegularSemilinearExtensionR8.special j alpha
    q.ker = jA.range ∧
      (∀ x : G ⋊[alpha] E, ∃ y : b.range, q y.val = q x) ∧
      b.range.comap jA = H0.comap j ∧ Function.Injective b := by
  dsimp only
  let q : (G ⋊[alpha] E) →* (T ⋊[tau] E) :=
    SemidirectProduct.map pi (MonoidHom.id E) hpi
  let b : (H0 ⋊[alphaH] E) →* (G ⋊[alpha] E) :=
    SemidirectProduct.map H0.subtype (MonoidHom.id E) hH
  let jA : S →* (G ⋊[alpha] E) := RegularSemilinearExtensionR8.special j alpha
  have hkernel : q.ker = jA.range := by
    ext x
    constructor
    · intro hx
      have hl : pi x.left = 1 := congrArg SemidirectProduct.left hx
      have hr : x.right = 1 := congrArg SemidirectProduct.right hx
      have hn : x.left ∈ j.range := by
        rw [← hker]
        exact hl
      obtain ⟨n, hn⟩ := hn
      refine ⟨n, ?_⟩
      apply SemidirectProduct.ext
      · exact hn
      · exact hr.symm
    · rintro ⟨n, rfl⟩
      have hn : pi (j n) = 1 := by
        change j n ∈ pi.ker
        rw [hker]
        exact ⟨n, rfl⟩
      change q (jA n) = 1
      apply SemidirectProduct.ext
      · exact hn
      · rfl
  have himage : ∀ x : G ⋊[alpha] E, ∃ y : b.range, q y.val = q x := by
    intro x
    obtain ⟨h, hh⟩ := hLang (pi x.left)
    let y : H0 ⋊[alphaH] E := ⟨h, x.right⟩
    refine ⟨⟨b y, ⟨y, rfl⟩⟩, ?_⟩
    apply SemidirectProduct.ext
    · exact hh
    · rfl
  have hpre : b.range.comap jA = H0.comap j := by
    ext n
    constructor
    · rintro ⟨x, hx⟩
      have hl : x.left.val = j n := congrArg SemidirectProduct.left hx
      change j n ∈ H0
      rw [← hl]
      exact x.left.property
    · intro hn
      exact ⟨(⟨⟨j n, hn⟩, 1⟩ : H0 ⋊[alphaH] E), rfl⟩
  have hinj : Function.Injective b := by
    intro x y hxy
    apply SemidirectProduct.ext
    · exact Subtype.ext (congrArg SemidirectProduct.left hxy)
    · exact congrArg (fun z : G ⋊[alpha] E => z.right) hxy
  exact ⟨hkernel, himage, hpre, hinj⟩

end Feit.ProperLeviRegularQuotientR41
