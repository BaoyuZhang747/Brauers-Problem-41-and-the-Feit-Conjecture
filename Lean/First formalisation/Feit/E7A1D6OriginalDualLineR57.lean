import Feit.E7A1D6PrincipalFixedUpperR54
import Feit.TrialityIsolatedDualInvolutionR55

/-! Construct the rational line from the SAME complex duality character.
An involution has values in {1,-1}; injectivity of the rational scalar map
therefore constructs its rational homomorphism without a supplied Q-model.
The actual Levi central duality map and positive-field compatibility remain
precise original inputs. This does not construct the algebraic dual group. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalDualLineR57
open E7A1D6PrincipalFixedUpperR54 (complexLine)

private theorem exists_rational_lift {M : Type*} [Group M]
    (kappa : M →* ℂˣ) (hsquare : ∀ x, kappa x ^ 2 = 1) :
    ∃ kappaQ : M →* ℚˣ, complexLine kappaQ = kappa := by
  let u := Units.map (algebraMap ℚ ℂ).toMonoidHom
  have hu : Function.Injective u :=
    Units.map_injective (algebraMap ℚ ℂ).injective
  have hrange : ∀ x : M, ∃ q : ℚˣ, u q = kappa x := by
    intro x
    rcases Units.eq_or_eq_neg_of_sq_eq_sq (kappa x) 1
      (by simpa only [one_pow] using hsquare x) with hx | hx
    · exact ⟨1, (map_one u).trans hx.symm⟩
    · refine ⟨-1, ?_⟩
      rw [hx]
      apply Units.ext
      change ((-1 : ℚ) : ℂ) = -1
      norm_num
  choose f hf using hrange
  let kappaQ : M →* ℚˣ :=
    { toFun := f
      map_one' := by
        apply hu
        rw [hf, map_one, map_one]
      map_mul' := by
        intro x y
        apply hu
        simp only [map_mul, hf] }
  refine ⟨kappaQ, ?_⟩
  apply MonoidHom.ext
  intro x
  exact hf x

/-- The rational source is chosen from the actual complex order-two line. -/
def rationalSource {M : Type*} [Group M]
    (kappa : M →* ℂˣ) (hsquare : ∀ x, kappa x ^ 2 = 1) : M →* ℚˣ :=
  Classical.choose (exists_rational_lift kappa hsquare)

/-- Literal scalar extension recovers the original complex character. -/
theorem rationalSource_complex {M : Type*} [Group M]
    (kappa : M →* ℂˣ) (hsquare : ∀ x, kappa x ^ 2 = 1) :
    complexLine (rationalSource kappa hsquare) = kappa :=
  Classical.choose_spec (exists_rational_lift kappa hsquare)

/-- The same dual involution supplies the nontrivial rational Levi line,
its square law and its positive-field power law. -/
theorem original_dual_line {M Td : Type*} [Group M] [Group Td]
    (delta : Td →* (M →* ℂˣ)) (hinj : Function.Injective delta)
    (s : Td) (hne : s ≠ 1) (hsquare : s ^ 2 = 1)
    (phi : MulAut M) (p : ℕ)
    (hfield : ∀ x, delta s (phi x) = delta (s ^ p) x) :
    let kappaQ := rationalSource (delta s)
      (TrialityIsolatedDualInvolutionR55.original_quadratic delta s hsquare)
    complexLine kappaQ = delta s ∧ kappaQ ≠ 1 ∧
      (∀ x, kappaQ x ^ 2 = 1) ∧
      (∀ x, kappaQ (phi x) = kappaQ x ^ p) := by
  dsimp only
  let kappaQ := rationalSource (delta s)
    (TrialityIsolatedDualInvolutionR55.original_quadratic delta s hsquare)
  have hQ : complexLine kappaQ = delta s := rationalSource_complex _ _
  let u := Units.map (algebraMap ℚ ℂ).toMonoidHom
  have hu : Function.Injective u :=
    Units.map_injective (algebraMap ℚ ℂ).injective
  have hvalue (x : M) : u (kappaQ x) = delta s x :=
    congrArg (fun k : M →* ℂˣ => k x) hQ
  refine ⟨hQ, ?_, ?_, ?_⟩
  · intro h
    change kappaQ = 1 at h
    apply TrialityIsolatedDualInvolutionR55.original_nontrivial delta hinj s hne
    rw [← hQ, h]
    apply MonoidHom.ext
    intro x
    exact map_one u
  · intro x
    apply hu
    rw [map_pow, map_one, hvalue]
    exact TrialityIsolatedDualInvolutionR55.original_quadratic delta s hsquare x
  · intro x
    apply hu
    rw [map_pow, hvalue, hvalue]
    simpa only [map_pow, MonoidHom.pow_apply] using hfield x

end Feit.E7A1D6OriginalDualLineR57
