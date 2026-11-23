import Feit.G2OriginalScalarSwapR28
import Feit.CyclicPairSwapActionR20
import Feit.CyclicAutomorphismCharacters

/-! Original mixed scalar-character inertia is the literal field subgroup.
The already constructed pair-swap action is identified with the original
character action through the SAME automorphism dictionary. The existing
cyclic square-subgroup theorem is reused, not reproved. -/
noncomputable section
open scoped Classical
namespace Feit.G2OriginalScalarInertiaR28
open Feit.EndomorphismFixedPeriodR11 Feit.G2OriginalPrincipalInterfacesR28
open Feit.CyclicAutomorphismAmbient Feit.CyclicAutomorphismRepresentationR14

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (R : PrimitiveRecognition sigma f hr D hq)
  (A : AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr

def labelAction : Ambient phi →* Equiv.Perm (Bool × Bool) :=
  CyclicPairSwapActionR20.action Bool phi (by rw [A.order]; exact dvd_mul_right 2 f)

private def compatible : Subgroup (Ambient phi) where
  carrier := {a | ∀ (p : Bool × Bool) (g : S),
    R.character (.inl (labelAction sigma f hr A a p)) (A.equivalence a g) =
      R.character (.inl p) g}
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
    SemidirectProduct.inl g ∈ compatible sigma f hr D hq R A := by
  intro p x
  change R.character (.inl (CyclicPairSwapActionR20.action Bool phi _
    (SemidirectProduct.inl g) p)) (A.equivalence (SemidirectProduct.inl g) x) = _
  rw [CyclicPairSwapActionR20.action_inl, A.normal_value]
  exact Irr.apply_conj _ x g

private theorem generator_compatible :
    generatorElement phi ∈ compatible sigma f hr D hq R A := by
  rintro ⟨a, b⟩ g
  change R.character (.inl (CyclicPairSwapActionR20.action Bool phi _
    (generatorElement phi) (a, b))) (A.equivalence (generatorElement phi) g) = _
  rw [CyclicPairSwapActionR20.action_generator, A.generator_value]
  exact (G2OriginalScalarSwapR28.original_character_swap sigma f hr D hq R a b g).symm

theorem original_label_action (a : Ambient phi) (p : Bool × Bool) (g : S) :
    R.character (.inl (labelAction sigma f hr A a p)) (A.equivalence a g) =
      R.character (.inl p) g := by
  have hright : a.right ∈ Subgroup.zpowers (generatorAut phi) := by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp a.right.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨z, Subtype.ext hz⟩
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hright
  have he : a = SemidirectProduct.inl a.left * generatorElement phi ^ z := by
    calc
      a = SemidirectProduct.inl a.left * SemidirectProduct.inr a.right :=
        (SemidirectProduct.inl_left_mul_inr_right a).symm
      _ = _ := by rw [← hz, map_zpow]; rfl
  have hm : a ∈ compatible sigma f hr D hq R A := by
    rw [he]
    exact (compatible sigma f hr D hq R A).mul_mem
      (normal_compatible sigma f hr D hq R A a.left)
      ((compatible sigma f hr D hq R A).zpow_mem
        (generator_compatible sigma f hr D hq R A) z)
  exact hm p g

theorem original_character_fixed_iff (a : Ambient phi) (p : Bool × Bool) :
    (∀ g : S, R.character (.inl p) (A.equivalence a g) = R.character (.inl p) g) ↔
      labelAction sigma f hr A a p = p := by
  constructor
  · intro h
    have hc : R.character (.inl (labelAction sigma f hr A a p)) = R.character (.inl p) := by
      apply Irr.ext
      intro x
      obtain ⟨g, rfl⟩ := (A.equivalence a).surjective x
      exact (original_label_action sigma f hr D hq R A a p g).trans (h g).symm
    exact Sum.inl.inj (R.injective hc)
  · intro h g
    simpa only [h] using original_label_action sigma f hr D hq R A a p g

theorem mixed_fixed_iff_field (a b : Bool) (hne : a ≠ b) (x : Ambient phi) :
    (∀ g : S, R.character (.inl (a, b)) (A.equivalence x g) = R.character (.inl (a, b)) g) ↔
      x ∈ CyclicSquareAmbientR19.squareSubgroup phi :=
  (original_character_fixed_iff sigma f hr D hq R A x (a, b)).trans
    (CyclicPairSwapActionR20.fixed_iff_square Bool phi _ a b hne x)

theorem mixed_inertia_eq_field (a b : Bool) (hne : a ≠ b) :
    characterStabilizer (R.character (.inl (a, b))) =
      (CyclicSquareAmbientR19.squareSubgroup phi).map A.equivalence.toMonoidHom := by
  ext y
  obtain ⟨x, rfl⟩ := A.equivalence.surjective y
  change (∀ g : S, R.character (.inl (a, b)) (A.equivalence x g) = R.character (.inl (a, b)) g) ↔ _
  rw [mixed_fixed_iff_field sigma f hr D hq R A a b hne x]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact (A.equivalence.injective he) ▸ hz

end Feit.G2OriginalScalarInertiaR28
