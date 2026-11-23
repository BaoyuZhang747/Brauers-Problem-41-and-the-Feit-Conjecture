import Feit.F4OriginalSquareActionR30
import Feit.G2OriginalFieldAmbientR28
import Feit.G2OriginalScalarInertiaR28

/-! Actual full automorphism inertia for the original F4 principal character.
The structural recognition interface is generic: no G2 parameter, character
label or desired inertia equality occurs in it. Inner invariance reduces the
original ambient action to its literal cyclic component. -/
noncomputable section
namespace Feit.F4OriginalCharacterInertiaR30
open EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open CyclicAutomorphismAmbient

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)

theorem character_value_outer (chi : Irr (fixed sigma (2 * f)))
    (x : Ambient (automorphism sigma (2 * f) hr)) (g : fixed sigma (2 * f)) :
    chi (A.equivalence x g) = chi (x.right.val g) := by
  have h := congrArg
    (fun a : Ambient (automorphism sigma (2 * f) hr) →* MulAut (fixed sigma (2 * f)) =>
      a x g) (G2OriginalFaithfulAmbientR28.action_eq sigma f hr A)
  exact (congrArg chi h.symm).trans
    ((congrArg chi (CyclicLiftSourceTransportR14.action_apply
      (automorphism sigma (2 * f) hr) x g)).trans
        (Irr.apply_conj chi (x.right.val g) x.left))

include A in
theorem stable_stabilizer (chi : Irr (fixed sigma (2 * f)))
    (hinv : ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g) :
    characterStabilizer chi = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro a
  obtain ⟨x, rfl⟩ := A.equivalence.surjective a
  intro g
  exact (character_value_outer sigma f hr A chi x g).trans
    (character_zpowers_invariant (automorphism sigma (2 * f) hr) chi hinv x.right g)

include A in
theorem stable_action_image (chi : Irr (fixed sigma (2 * f)))
    (hinv : ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g) :
    (conjugationImage (normal (automorphism sigma (2 * f) hr))).map
      (MulAut.congr (normalEquiv (automorphism sigma (2 * f) hr)).symm).toMonoidHom =
        characterStabilizer chi := by
  rw [G2OriginalFaithfulAmbientR28.action_image sigma f hr A,
    stable_stabilizer sigma f hr A chi hinv]

variable (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)

include H in
theorem nonstable_fixed_iff_square (chi : Irr (fixed sigma (2 * f)))
    (hchi : Principal sigma f hr D chi)
    (hnot : ¬ ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g)
    (x : Ambient (automorphism sigma (2 * f) hr)) :
    (∀ g, chi (A.equivalence x g) = chi g) ↔
      x ∈ CyclicSquareAmbientR19.squareSubgroup (automorphism sigma (2 * f) hr) := by
  have heq := F4OriginalSquareActionR30.nonstable_inertia_image
    sigma f hr D n H chi hchi hnot
  rw [CyclicCharacterStabilizerR12.stabilizer_image] at heq
  rw [CyclicSquareAmbientR19.mem_squareSubgroup, ← heq]
  change (∀ g, chi (A.equivalence x g) = chi g) ↔
    x.right.val ∈ Subgroup.zpowers (automorphism sigma (2 * f) hr) ∧
      Irr.automorphism x.right.val chi = chi
  constructor
  · intro hx
    refine ⟨x.right.property, (Irr.automorphism_eq_self_iff _ chi).mpr ?_⟩
    intro g
    exact (character_value_outer sigma f hr A chi x g).symm.trans (hx g)
  · rintro ⟨_, hx⟩ g
    exact (character_value_outer sigma f hr A chi x g).trans
      ((Irr.automorphism_eq_self_iff _ chi).mp hx g)

include H in
theorem nonstable_stabilizer (chi : Irr (fixed sigma (2 * f)))
    (hchi : Principal sigma f hr D chi)
    (hnot : ¬ ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g) :
    characterStabilizer chi =
      (CyclicSquareAmbientR19.squareSubgroup (automorphism sigma (2 * f) hr)).map
        A.equivalence.toMonoidHom := by
  ext a
  obtain ⟨x, rfl⟩ := A.equivalence.surjective a
  change (∀ g, chi (A.equivalence x g) = chi g) ↔ _
  rw [nonstable_fixed_iff_square sigma f hr A D n H chi hchi hnot x]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact (A.equivalence.injective he) ▸ hy

include A H in
theorem nonstable_action_image (chi : Irr (fixed sigma (2 * f)))
    (hchi : Principal sigma f hr D chi)
    (hnot : ¬ ∀ g, chi (automorphism sigma (2 * f) hr g) = chi g) :
    (conjugationImage (normal (automorphism sigma (2 * f) hr ^ 2))).map
      (MulAut.congr (normalEquiv (automorphism sigma (2 * f) hr ^ 2)).symm).toMonoidHom =
        characterStabilizer chi := by
  rw [G2OriginalFieldAmbientR28.action_image sigma f hr A,
    nonstable_stabilizer sigma f hr A D n H chi hchi hnot]

end Feit.F4OriginalCharacterInertiaR30
