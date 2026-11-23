import Feit.F4OriginalCharacterInertiaR30
import Feit.CyclicPairSwapActionR20

/-! Original middle-Levi scalar constituents have the literal field inertia.
The character enumeration and its generator covariance are internal seams,
discharged by the same original rational Hecke decomposition. The actual
cyclic pair stabilizer theorem is reused; no inertia is a cited input. -/
noncomputable section
namespace Feit.F4MiddleLeviCharacterInertiaR30
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
  (chars : Bool × Bool → Irr (fixed sigma (2 * f)))
  (hchars : Function.Injective chars)
  (hswap : ∀ (a b : Bool) (g : fixed sigma (2 * f)),
    chars (b, a) (automorphism sigma (2 * f) hr g) = chars (a, b) g)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr

def labelAction : Ambient phi →* Equiv.Perm (Bool × Bool) :=
  CyclicPairSwapActionR20.action Bool phi (by rw [A.order]; exact dvd_mul_right 2 f)

private def compatible : Subgroup (Ambient phi) where
  carrier := {x | ∀ (p : Bool × Bool) (g : S),
    chars (labelAction sigma f hr A x p) (A.equivalence x g) = chars p g}
  one_mem' := by intro p g; simp only [map_one]; rfl
  mul_mem' := by
    intro a b ha hb p g
    simp only [map_mul, Equiv.Perm.mul_apply, MulAut.mul_apply]
    exact (ha (labelAction sigma f hr A b p) (A.equivalence b g)).trans (hb p g)
  inv_mem' := by
    intro a ha p g
    have h := ha (labelAction sigma f hr A a⁻¹ p) (A.equivalence a⁻¹ g)
    simpa using h.symm

private theorem normal_compatible (g : S) :
    SemidirectProduct.inl g ∈ compatible sigma f hr A chars := by
  intro p x
  change chars (CyclicPairSwapActionR20.action Bool phi _
    (SemidirectProduct.inl g) p) (A.equivalence (SemidirectProduct.inl g) x) = _
  rw [CyclicPairSwapActionR20.action_inl, A.normal_value]
  exact Irr.apply_conj _ x g

include hswap in
private theorem generator_compatible :
    generatorElement phi ∈ compatible sigma f hr A chars := by
  rintro ⟨a, b⟩ g
  change chars (CyclicPairSwapActionR20.action Bool phi _
    (generatorElement phi) (a, b)) (A.equivalence (generatorElement phi) g) = _
  rw [CyclicPairSwapActionR20.action_generator, A.generator_value]
  exact hswap a b g

include hswap in
theorem original_label_action (x : Ambient phi) (p : Bool × Bool) (g : S) :
    chars (labelAction sigma f hr A x p) (A.equivalence x g) = chars p g := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp x.right.property
  have he : x = SemidirectProduct.inl x.left * generatorElement phi ^ z := by
    calc
      x = SemidirectProduct.inl x.left * SemidirectProduct.inr x.right :=
        (SemidirectProduct.inl_left_mul_inr_right x).symm
      _ = _ := by
        have hz' : generatorAut phi ^ z = x.right := Subtype.ext hz
        rw [← hz', map_zpow]
        rfl
  have hm : x ∈ compatible sigma f hr A chars := by
    rw [he]
    exact (compatible sigma f hr A chars).mul_mem
      (normal_compatible sigma f hr A chars x.left)
      ((compatible sigma f hr A chars).zpow_mem
        (generator_compatible sigma f hr A chars hswap) z)
  exact hm p g

include hchars hswap in
theorem original_character_fixed_iff (x : Ambient phi) (p : Bool × Bool) :
    (∀ g : S, chars p (A.equivalence x g) = chars p g) ↔
      labelAction sigma f hr A x p = p := by
  constructor
  · intro h
    apply hchars
    apply Irr.ext
    intro y
    obtain ⟨g, rfl⟩ := (A.equivalence x).surjective y
    exact (original_label_action sigma f hr A chars hswap x p g).trans (h g).symm
  · intro h g
    simpa only [h] using original_label_action sigma f hr A chars hswap x p g

include hchars hswap in
theorem mixed_fixed_iff_field (a b : Bool) (hne : a ≠ b) (x : Ambient phi) :
    (∀ g : S, chars (a, b) (A.equivalence x g) = chars (a, b) g) ↔
      x ∈ CyclicSquareAmbientR19.squareSubgroup phi :=
  (original_character_fixed_iff sigma f hr A chars hchars hswap x (a, b)).trans
    (CyclicPairSwapActionR20.fixed_iff_square Bool phi _ a b hne x)

include hchars hswap in
theorem mixed_stabilizer (a b : Bool) (hne : a ≠ b) :
    characterStabilizer (chars (a, b)) =
      (CyclicSquareAmbientR19.squareSubgroup phi).map A.equivalence.toMonoidHom := by
  ext y
  obtain ⟨x, rfl⟩ := A.equivalence.surjective y
  change (∀ g : S, chars (a, b) (A.equivalence x g) = chars (a, b) g) ↔ _
  rw [mixed_fixed_iff_field sigma f hr A chars hchars hswap a b hne x]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact (A.equivalence.injective he) ▸ hz

include A hchars hswap in
theorem mixed_action_image (a b : Bool) (hne : a ≠ b) :
    (conjugationImage (normal (phi ^ 2))).map
      (MulAut.congr (normalEquiv (phi ^ 2)).symm).toMonoidHom =
        characterStabilizer (chars (a, b)) := by
  rw [G2OriginalFieldAmbientR28.action_image sigma f hr A,
    mixed_stabilizer sigma f hr A chars hchars hswap a b hne]

end Feit.F4MiddleLeviCharacterInertiaR30
