import Feit.SimpleProductWreath
import Mathlib.GroupTheory.IsPerfect

/-!
# The standard structure input for finite chief factors

The sole published input below is the finite specialization of Robinson,
`A Course in the Theory of Groups`, Theorem 3.3.15(ii), printed pp. 87--88:
a nontrivial finite characteristically simple group is a direct product of
isomorphic finite simple groups. No inhabitant of that input is asserted.

Nonabelianness of the factors of a perfect section and transitivity of the
actual ambient conjugation action are proved separately. In particular no
primitive-character or Feit conclusion is part of the structural input.
-/

noncomputable section
namespace Feit.ChiefFactorStructure

universe u

/-- Simplicity with respect to an actual group of operators. -/
def IsActionSimple {G Q : Type*} [Group G] [Group Q]
    (a : G →* MulAut Q) : Prop :=
  ∀ K : Subgroup Q, (∀ g x, x ∈ K → a g x ∈ K) → K = ⊥ ∨ K = ⊤

/-- The literal characteristic-subgroup formulation in Robinson's theorem. -/
def IsCharacteristicallySimple (Q : Type*) [Group Q] : Prop :=
  Nontrivial Q ∧ ∀ K : Subgroup Q, K.Characteristic → K = ⊥ ∨ K = ⊤

theorem characteristicallySimple_of_actionSimple
    {G Q : Type*} [Group G] [Group Q] [Nontrivial Q]
    (a : G →* MulAut Q) (h : IsActionSimple a) : IsCharacteristicallySimple Q := by
  refine ⟨inferInstance, fun K hK => h K ?_⟩
  intro g x hx
  exact (Subgroup.characteristic_iff_le_comap.mp hK (a g)) hx

/-- An actual simple group and actual direct-power isomorphism. -/
structure SimplePower (Q : Type u) [Group Q] where
  S : Type u
  group : Group S
  finite : Finite S
  simple : letI := group; IsSimpleGroup S
  d : ℕ
  positive : 0 < d
  equiv : letI := group; Q ≃* (Fin d → S)

attribute [instance] SimplePower.group SimplePower.finite SimplePower.simple

/-- Named standard background input; it is not installed as an axiom or instance.
The positive number of factors is part of the nontrivial finite specialization. -/
def FiniteCharacteristicallySimpleInput : Prop :=
  ∀ (Q : Type u) [Group Q] [Finite Q], IsCharacteristicallySimple Q →
    Nonempty (SimplePower Q)

namespace SimplePower

variable {Q : Type u} [Group Q] (D : SimplePower Q)

/-- Coordinate projection is an actual surjective homomorphism of the section. -/
def factorMap (i : Fin D.d) : Q →* D.S :=
  (Pi.evalMonoidHom (fun _ : Fin D.d => D.S) i).comp D.equiv.toMonoidHom

theorem factorMap_surjective (i : Fin D.d) : Function.Surjective (D.factorMap i) := by
  intro s
  refine ⟨D.equiv.symm (fun _ => s), ?_⟩
  simp [factorMap]

theorem factor_perfect [Group.IsPerfect Q] : Group.IsPerfect D.S :=
  Group.IsPerfect.ofSurjective (D.factorMap_surjective ⟨0, D.positive⟩)

/-- The abelian branch of the standard structure theorem is ruled out by
the already-proved perfectness of the actual chief section. -/
theorem factor_nonabelian [Group.IsPerfect Q] : ∃ x y : D.S, x * y ≠ y * x := by
  let := D.factor_perfect
  by_contra! h
  have hc : IsMulCommutative D.S := ⟨⟨h⟩⟩
  exact Group.IsPerfect.not_isMulCommutative D.S hc

end SimplePower

theorem isActionSimple_congr {G Q P : Type*} [Group G] [Group Q] [Group P]
    (a : G →* MulAut Q) (e : Q ≃* P) (h : IsActionSimple a) :
    IsActionSimple ((MulAut.congr e).toMonoidHom.comp a) := by
  intro K hK
  have he := h (K.comap e.toMonoidHom) (by
    intro g x hx
    have hv := hK g (e x) hx
    simpa using hv)
  rcases he with he | he
  · left
    apply le_bot_iff.mp
    intro p hp
    have hx : e.symm p ∈ K.comap e.toMonoidHom := by simpa using hp
    rw [he] at hx
    have hx1 : e.symm p = 1 := hx
    have := congrArg e hx1
    simpa using this
  · right
    apply top_unique
    intro p _
    have hx : e.symm p ∈ K.comap e.toMonoidHom := by rw [he]; trivial
    simpa using hx

section Transitivity

variable {G S I : Type*} [Group G] [Group S] [Finite S] [IsSimpleGroup S]
  [DecidableEq I] [Finite I]
  (hna : ∃ x y : S, x * y ≠ y * x) (a : G →* MulAut (I → S))

open SimpleProductAutomorphisms

/-- Coordinates belonging to the actual orbit of a specified factor. -/
def coordinateOrbit (i : I) : Set I :=
  {j | ∃ g : G, permutation hna (a g) i = j}

/-- The literal subproduct on that orbit, described by its vanishing coordinates. -/
def orbitSubproduct (i : I) : Subgroup (I → S) where
  carrier := {x | ∀ j, j ∉ coordinateOrbit hna a i → x j = 1}
  one_mem' := by intro j _; rfl
  mul_mem' := by intro x y hx hy j hj; simp [hx j hj, hy j hj]
  inv_mem' := by intro x hx j hj; simp [hx j hj]

theorem orbitSubproduct_invariant (i : I) (g : G) (x : I → S)
    (hx : x ∈ orbitSubproduct hna a i) : a g x ∈ orbitSubproduct hna a i := by
  intro j hj
  obtain ⟨k, rfl⟩ := (permutation hna (a g)).surjective j
  rw [permutation_apply hna]
  have hk : k ∉ coordinateOrbit hna a i := by
    rintro ⟨t, ht⟩
    apply hj
    refine ⟨g * t, ?_⟩
    rw [map_mul, permutation_mul]
    change permutation hna (a g) (permutation hna (a t) i) = _
    rw [ht]
  rw [hx k hk, map_one]

/-- Ambient minimality forces the actual permutation action on simple factors
to be transitive; transitivity is not included in the standard structure input. -/
theorem coordinate_transitive (h : IsActionSimple a) (i j : I) :
    ∃ g : G, permutation hna (a g) i = j := by
  have hi : i ∈ coordinateOrbit hna a i := by
    exact ⟨1, by simp⟩
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  have hsingle : Pi.mulSingle i s ∈ orbitSubproduct hna a i := by
    intro k hk
    have hki : k ≠ i := by intro he; subst k; exact hk hi
    exact Pi.mulSingle_eq_of_ne hki _
  have htop : orbitSubproduct hna a i = ⊤ := by
    rcases h (orbitSubproduct hna a i) (orbitSubproduct_invariant hna a i) with hb | ht
    · rw [hb] at hsingle
      have he : Pi.mulSingle i s = (1 : I → S) := hsingle
      exact False.elim (hs (by simpa using congrFun he i))
    · exact ht
  by_contra hn
  have hsinglej : Pi.mulSingle j s ∈ orbitSubproduct hna a i := by rw [htop]; trivial
  exact hs (by simpa using hsinglej j hn)

end Transitivity
end Feit.ChiefFactorStructure
