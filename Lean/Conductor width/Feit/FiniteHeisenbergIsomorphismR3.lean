import Feit.FiniteHeisenbergCharacterR2
import Feit.VirtualCentralizerTheorem

/-!
Transport between different actual finite Heisenberg groups. An ambient group
isomorphism preserving the actual normal subgroups restricts to an isomorphism
of them. Compatibility of the two genuine linear characters transfers all
Heisenberg hypotheses and identifies the constructed irreducible characters.
This applies to a transformed Hermitian form without assuming that the original
form is fixed. It assumes no character equality, extension or uniqueness result.
-/

noncomputable section
open scoped Classical commutatorElement
namespace Feit.FiniteHeisenbergIsomorphismR3
open FiniteHeisenbergCharacterR2

variable {U V : Type*} [Group U] [Group V]
  (N : Subgroup U) (M : Subgroup V) (e : U ≃* V)
  (hN : ∀ u : U, e u ∈ M ↔ u ∈ N)

/-- The actual restriction, with inverse induced by the same group isomorphism. -/
def restriction : N ≃* M where
  toFun n := ⟨e n, (hN n).mpr n.property⟩
  invFun m := ⟨e.symm m, (hN (e.symm m)).mp
    (by simp only [e.apply_symm_apply]; exact m.property)⟩
  left_inv n := Subtype.ext (e.symm_apply_apply n)
  right_inv m := Subtype.ext (e.apply_symm_apply m)
  map_mul' n n' := Subtype.ext (e.map_mul n n')

@[simp] theorem restriction_coe (n : N) : (restriction N M e hN n : V) = e n := rfl

include hN in
theorem index_eq : N.index = M.index := by
  have heq : M.comap e.toMonoidHom = N := Subgroup.ext hN
  have hi := M.index_comap_of_surjective (f := e.toMonoidHom) e.surjective
  rw [heq] at hi
  exact hi

variable [N.Normal] [M.Normal]

theorem restriction_conjugation (u : U) (n : N) :
    restriction N M e hN (conjugationAction N u n) =
      conjugationAction M (e u) (restriction N M e hN n) := by
  apply Subtype.ext
  change e (u * n * u⁻¹) = e u * e n * (e u)⁻¹
  simp only [map_mul, map_inv]

variable (θ : N →* ℂˣ) (θ' : M →* ℂˣ)
  (hθ : ∀ n : N, θ' (restriction N M e hN n) = θ n)
  (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
  (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
  (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

include hθ hinv in
theorem target_invariant (v : V) (m : M) :
    θ' (conjugationAction M v m) = θ' m := by
  obtain ⟨u, rfl⟩ := e.surjective v
  obtain ⟨n, rfl⟩ := (restriction N M e hN).surjective m
  rw [← restriction_conjugation, hθ, hinv, hθ]

include hN hcomm in
omit [N.Normal] [M.Normal] in
theorem target_commutator_mem (v w : V) : ⁅v, w⁆ ∈ M := by
  have h := (hN ⁅e.symm v, e.symm w⁆).mpr (hcomm (e.symm v) (e.symm w))
  simpa only [map_commutatorElement, e.apply_symm_apply] using h

include hθ hradical in
omit [N.Normal] [M.Normal] in
theorem target_radical (v : V) (hv : v ∉ M) :
    ∃ w : V, θ' ⟨⁅v, w⁆, target_commutator_mem N M e hN hcomm v w⟩ ≠ 1 := by
  have hsource : e.symm v ∉ N := (hN (e.symm v)).not.mp
    (by simpa only [e.apply_symm_apply] using hv)
  obtain ⟨u, hu⟩ := hradical (e.symm v) hsource
  refine ⟨e u, ?_⟩
  have he : restriction N M e hN ⟨⁅e.symm v, u⁆, hcomm (e.symm v) u⟩ =
      ⟨⁅v, e u⁆, target_commutator_mem N M e hN hcomm v (e u)⟩ := by
    apply Subtype.ext
    change e ⁅e.symm v, u⁆ = ⁅v, e u⁆
    simp only [map_commutatorElement, e.apply_symm_apply]
  rw [← he, hθ]
  exact hu

variable [Finite U] [Finite V]

/-- The target irreducible is constructed using the transferred hypotheses. -/
def transportedCharacter : Irr V :=
  character M θ' (target_invariant N M e hN θ θ' hθ hinv)
    (target_commutator_mem N M e hN hcomm)
    (target_radical N M e hN θ θ' hθ hcomm hradical)

theorem transportedCharacter_degree :
    (transportedCharacter N M e hN θ θ' hθ hinv hcomm hradical).degree =
      (character N θ hinv hcomm hradical).degree := by
  have ht := character_degree_sq M θ' (target_invariant N M e hN θ θ' hθ hinv)
    (target_commutator_mem N M e hN hcomm)
    (target_radical N M e hN θ θ' hθ hcomm hradical)
  have hs := character_degree_sq N θ hinv hcomm hradical
  change (transportedCharacter N M e hN θ θ' hθ hinv hcomm hradical).degree ^ 2 = M.index at ht
  rw [index_eq N M e hN] at hs
  nlinarith

/-- Literal forward values: target(e u) equals the original character at u. -/
theorem transportedCharacter_apply (u : U) :
    transportedCharacter N M e hN θ θ' hθ hinv hcomm hradical (e u) =
      character N θ hinv hcomm hradical u := by
  by_cases hu : u ∈ N
  · have ht := character_on_normal M θ' (target_invariant N M e hN θ θ' hθ hinv)
      (target_commutator_mem N M e hN hcomm)
      (target_radical N M e hN θ θ' hθ hcomm hradical)
      (restriction N M e hN ⟨u, hu⟩)
    change transportedCharacter N M e hN θ θ' hθ hinv hcomm hradical (e u) =
      ((transportedCharacter N M e hN θ θ' hθ hinv hcomm hradical).degree : ℂ) *
        (θ' (restriction N M e hN ⟨u, hu⟩) : ℂ) at ht
    rw [transportedCharacter_degree, hθ] at ht
    exact ht.trans (character_on_normal N θ hinv hcomm hradical ⟨u, hu⟩).symm
  · have ht := character_off_normal M θ' (target_invariant N M e hN θ θ' hθ hinv)
      (target_commutator_mem N M e hN hcomm)
      (target_radical N M e hN θ θ' hθ hcomm hradical) (e u) ((hN u).not.mpr hu)
    exact ht.trans (character_off_normal N θ hinv hcomm hradical u hu).symm

theorem transportedCharacter_eq_pullback :
    transportedCharacter N M e hN θ θ' hθ hinv hcomm hradical =
      VirtualFiberProduct.pullbackIrr e.symm (character N θ hinv hcomm hradical) := by
  ext v
  obtain ⟨u, rfl⟩ := e.surjective v
  rw [VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply]
  exact transportedCharacter_apply N M e hN θ θ' hθ hinv hcomm hradical u

theorem transportedCharacter_field :
    (transportedCharacter N M e hN θ θ' hθ hinv hcomm hradical).field =
      (character N θ hinv hcomm hradical).field := by
  rw [transportedCharacter_eq_pullback, VirtualCentralizer.pullbackIrr_field]

include hθ in
/-- Existing source and target constructions give exactly the same values;
the target proof witnesses need not be the internally transferred ones. -/
theorem compatible_characters_apply
    (hinv' : ∀ v : V, ∀ m : M, θ' (conjugationAction M v m) = θ' m)
    (hcomm' : ∀ v w : V, ⁅v, w⁆ ∈ M)
    (hradical' : ∀ v : V, v ∉ M → ∃ w : V, θ' ⟨⁅v, w⁆, hcomm' v w⟩ ≠ 1)
    (u : U) :
    character M θ' hinv' hcomm' hradical' (e u) =
      character N θ hinv hcomm hradical u :=
  transportedCharacter_apply N M e hN θ θ' hθ hinv hcomm hradical u

end Feit.FiniteHeisenbergIsomorphismR3
