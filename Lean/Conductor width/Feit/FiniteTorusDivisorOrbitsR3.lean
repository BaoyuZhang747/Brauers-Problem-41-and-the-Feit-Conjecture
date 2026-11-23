import Feit.FiniteTorusNormOrbitsR3
import Feit.ScalarTorusNormDivisorsR3

/-! Actual norm inflation at divisor levels preserves and reflects genuine
dual Frobenius orbits when the constructed norm is surjective. These lemmas
provide representative independence for minimal-degree Fourier terms. -/

noncomputable section
namespace Feit.FiniteTorusDivisorOrbitsR3
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open ScalarTorusNormDivisorsR3

variable {T : Type*} [CommGroup T] (φ : MulAut T) (m d : ℕ) (hdiv : d ∣ m)
  (R : Type*) [CommRing R]

theorem inflateTo_characterFrobenius (ξ : Characters φ d R) :
    inflateTo φ m d hdiv (characterFrobenius φ d R ξ) =
      characterFrobenius φ m R (inflateTo φ m d hdiv ξ) := by
  apply MonoidHom.ext
  intro x
  exact congrArg ξ (normTo_frobenius φ m d hdiv x).symm

theorem inflateTo_zpow (z : ℤ) (ξ : Characters φ d R) :
    inflateTo φ m d hdiv (((characterFrobenius φ d R).toEquiv ^ z) ξ) =
      ((characterFrobenius φ m R).toEquiv ^ z) (inflateTo φ m d hdiv ξ) := by
  let f := (characterFrobenius φ d R).toEquiv
  let g := (characterFrobenius φ m R).toEquiv
  let k := inflateTo φ m d hdiv (C := Rˣ)
  have h (x) : k (f x) = g (k x) := inflateTo_characterFrobenius φ m d hdiv R x
  have hi (x) : k (f⁻¹ x) = g⁻¹ (k x) := by
    apply g.injective
    simpa using (h (f⁻¹ x)).symm
  have hz : ∀ x, k (((f,g)^z).1 x) = ((f,g)^z).2 (k x) := by
    apply zpow_induction_left (g := (f,g))
      (P := fun a : Equiv.Perm (Characters φ d R) × Equiv.Perm (Characters φ m R) =>
        ∀ x, k (a.1 x) = a.2 (k x))
    · intro x; rfl
    · intro a ha x
      exact (h (a.1 x)).trans (congrArg g (ha x))
    · intro a ha x
      exact (hi (a.1 x)).trans (congrArg (fun y => g.symm y) (ha x))
  simpa [f, g, k] using hz ξ

theorem inflateTo_injective (hnorm : Function.Surjective (normTo φ m d hdiv)) :
    Function.Injective (inflateTo φ m d hdiv : Characters φ d R → Characters φ m R) := by
  intro ξ ψ he
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := hnorm x
  exact DFunLike.congr_fun he y

theorem inflateTo_sameCycle_iff (hnorm : Function.Surjective (normTo φ m d hdiv))
    (ξ ψ : Characters φ d R) :
    Equiv.Perm.SameCycle (characterFrobenius φ m R).toEquiv
      (inflateTo φ m d hdiv ξ) (inflateTo φ m d hdiv ψ) ↔
    Equiv.Perm.SameCycle (characterFrobenius φ d R).toEquiv ξ ψ := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, inflateTo_injective φ m d hdiv R hnorm
      ((inflateTo_zpow φ m d hdiv R z ξ).trans hz)⟩
  · rintro ⟨z,hz⟩
    exact ⟨z, (inflateTo_zpow φ m d hdiv R z ξ).symm.trans
      (congrArg (inflateTo φ m d hdiv) hz)⟩

theorem inflateTo_minimalPeriod (hnorm : Function.Surjective (normTo φ m d hdiv))
    (ξ : Characters φ d R) :
    minimalPeriod (characterFrobenius φ d R) ξ =
      minimalPeriod (characterFrobenius φ m R) (inflateTo φ m d hdiv ξ) := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  have hf : Semiconj (inflateTo φ m d hdiv) (characterFrobenius φ d R)
      (characterFrobenius φ m R) := inflateTo_characterFrobenius φ m d hdiv R
  have hk := hf.iterate_right k ξ
  change ((characterFrobenius φ d R)^[k] ξ = ξ) ↔
    (characterFrobenius φ m R)^[k] (inflateTo φ m d hdiv ξ) = inflateTo φ m d hdiv ξ
  constructor
  · intro he; rw [← hk, he]
  · intro he
    exact inflateTo_injective φ m d hdiv R hnorm (hk.trans he)

theorem character_fixed_of_periodic (ξ : Characters φ m R)
    (hξ : IsPeriodicPt (characterFrobenius φ m R) d ξ) :
    ξ.comp (torusAutomorphism φ m ^ d).toMonoidHom = ξ := by
  apply MonoidHom.ext
  intro x
  have hx := DFunLike.congr_fun hξ x
  change ((characterAutomorphism (torusAutomorphism φ m) R)^[d] ξ) x = ξ x at hx
  rw [characterAutomorphism_iterate, ← aut_pow_apply] at hx
  exact hx

end Feit.FiniteTorusDivisorOrbitsR3
