import Feit.F4MiddleLeviCharacterInertiaR30

/-! The six unequal labels in the original isolated order-three F4 series.
The original positive exceptional generator exchanges the ordered long/short
factor labels; its square is the ordinary field generator.  Restricting to
the two distinct labels reuses the accepted native Bool-pair inertia theorem.
No character stabilizer equality is supplied as background. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4IsolatedUnequalLabelInertiaR34
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient

/-- The original two three-element factor lists give nine labels, six unequal. -/
theorem label_census : Fintype.card (Fin 3 × Fin 3) = 9 ∧
    Fintype.card {p : Fin 3 × Fin 3 // p.1 ≠ p.2} = 6 ∧
    Fintype.card {p : Fin 3 × Fin 3 // p.1 = p.2} = 3 := by decide

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
  (chars : Fin 3 × Fin 3 → Irr (fixed sigma (2 * f)))
  (hchars : Function.Injective chars)
  (hswap : ∀ (a b : Fin 3) (g : fixed sigma (2 * f)),
    chars (b, a) (automorphism sigma (2 * f) hr g) = chars (a, b) g)

include hchars in
/-- Injectivity transfers the finite census to the SAME original characters. -/
theorem original_character_census :
    (Finset.univ.map ⟨chars, hchars⟩).card = 9 ∧
    ((Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 ≠ p.2).map ⟨chars, hchars⟩).card = 6 := by
  constructor
  · rw [Finset.card_map]
    decide
  · rw [Finset.card_map]
    decide

include hswap in
/-- Positive ordinary Frobenius fixes every one of the nine original labels. -/
theorem ordinary_field_invariant (a b : Fin 3) (g : fixed sigma (2 * f)) :
    chars (a, b) ((automorphism sigma (2 * f) hr ^ 2) g) = chars (a, b) g := by
  simpa only [pow_two, MulAut.mul_apply] using
    (hswap b a (automorphism sigma (2 * f) hr g)).trans (hswap a b g)

include hchars hswap in
/-- Each unequal original label is moved by the exceptional generator. -/
theorem unequal_not_generator (a b : Fin 3) (hne : a ≠ b) :
    ¬ ∀ g, chars (a, b) (automorphism sigma (2 * f) hr g) = chars (a, b) g := by
  intro hfixed
  have he : chars (b, a) = chars (a, b) := by
    apply Irr.ext
    intro g
    exact (hswap b a g).symm.trans (hfixed g)
  exact hne (congrArg Prod.snd (hchars he))

include hchars hswap in
/-- The exact full automorphism inertia is the ordinary-field subgroup,
with its literal natural-action image. All cyclic/index-two theory is reused. -/
theorem unequal_stabilizer_and_action_image (a b : Fin 3) (hne : a ≠ b) :
    characterStabilizer (chars (a, b)) =
      (CyclicSquareAmbientR19.squareSubgroup (automorphism sigma (2 * f) hr)).map
        A.equivalence.toMonoidHom ∧
    (conjugationImage (normal (automorphism sigma (2 * f) hr ^ 2))).map
      (MulAut.congr (normalEquiv (automorphism sigma (2 * f) hr ^ 2)).symm).toMonoidHom =
        characterStabilizer (chars (a, b)) := by
  let e : Bool → Fin 3 := fun t => if t then b else a
  have he : Function.Injective e := by
    intro u v huv
    cases u <;> cases v
    · rfl
    · exact False.elim (hne huv)
    · exact False.elim (hne huv.symm)
    · rfl
  let family : Bool × Bool → Irr (fixed sigma (2 * f)) :=
    fun t => chars (e t.1, e t.2)
  have hfamily : Function.Injective family := by
    intro u v huv
    have hp := hchars huv
    apply Prod.ext
    · exact he (congrArg Prod.fst hp)
    · exact he (congrArg Prod.snd hp)
  have hfamilySwap : ∀ (u v : Bool) (g : fixed sigma (2 * f)),
      family (v, u) (automorphism sigma (2 * f) hr g) = family (u, v) g := by
    intro u v g
    exact hswap (e u) (e v) g
  exact ⟨F4MiddleLeviCharacterInertiaR30.mixed_stabilizer
      sigma f hr A family hfamily hfamilySwap false true (by decide),
    F4MiddleLeviCharacterInertiaR30.mixed_action_image
      sigma f hr A family hfamily hfamilySwap false true (by decide)⟩

end Feit.F4IsolatedUnequalLabelInertiaR34
