import Feit.ConductorWidthSubdirect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Subdirect products of pairwise nonisomorphic simple groups

The hypotheses refer to the actual subgroup and its literal coordinate
projections. Induction splits a finite product into its tail and first
factor, applies the two-factor subdirect lemma, and transports membership
back along the injective splitting map.
-/

noncomputable section
namespace Feit.ConductorWidth

universe u

theorem subdirect_fin_eq_top :
    ∀ (n : ℕ) (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)],
      Pairwise (fun i j => ¬ Nonempty (A i ≃* A j)) →
      ∀ (H : Subgroup (∀ i, A i)),
        (∀ i, Function.Surjective (fun h : H => h.val i)) → H = ⊤ := by
  intro n
  induction n with
  | zero =>
      intro A instG instS hne H hproj
      apply top_unique
      intro g _
      have hg : g = 1 := Subsingleton.elim _ _
      rw [hg]
      exact H.one_mem
  | succ n ih =>
      intro A instG instS hne H hproj
      let T := ∀ i : Fin n, A i.succ
      let tail : (∀ i, A i) →* T :=
        { toFun := fun g i => g i.succ
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      let split : (∀ i, A i) →* (T × A 0) :=
        { toFun := fun g => (tail g, g 0)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hsplit : Function.Injective split := by
        intro x y hxy
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact congrArg Prod.snd hxy
        · exact congrFun (congrArg Prod.fst hxy) j
      let J := H.map tail
      have hJproj : ∀ i : Fin n, Function.Surjective (fun h : J => h.val i) := by
        intro i a
        obtain ⟨g, hg⟩ := hproj i.succ a
        exact ⟨⟨tail g, ⟨g, g.property, rfl⟩⟩, hg⟩
      have hJ : J = ⊤ := ih (fun i : Fin n => A i.succ)
        (fun i j hij => hne (fun heq => hij (Fin.succ_injective n heq))) J hJproj
      let K := H.map split
      have hA : Function.Surjective (Prod.fst ∘ K.subtype) := by
        intro a
        have ha : a ∈ J := hJ ▸ Subgroup.mem_top a
        obtain ⟨g, hg, hga⟩ := ha
        exact ⟨⟨split g, ⟨g, hg, rfl⟩⟩, hga⟩
      have hS : Function.Surjective (Prod.snd ∘ K.subtype) := by
        intro a
        obtain ⟨g, hg⟩ := hproj 0 a
        exact ⟨⟨split g, ⟨g, g.property, rfl⟩⟩, hg⟩
      have hK : K = ⊤ := subdirect_product_eq_top K hA hS (fun f =>
        no_surjective_pi_of_nonisomorphic (fun i : Fin n => A i.succ)
          (fun i => hne (Fin.succ_ne_zero i)) f)
      apply top_unique
      intro g _
      have hg : split g ∈ K := hK ▸ Subgroup.mem_top (split g)
      obtain ⟨x, hx, hxeq⟩ := hg
      exact hsplit hxeq ▸ hx

/-- A subgroup of a finite product of pairwise nonisomorphic simple groups
is the whole product if every one of its coordinate projections is onto. -/
theorem subdirect_pi_eq_top {I : Type*} [Finite I]
    (A : I → Type u) [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)]
    (hne : Pairwise (fun i j => ¬ Nonempty (A i ≃* A j)))
    (H : Subgroup (∀ i, A i))
    (hproj : ∀ i, Function.Surjective (fun h : H => h.val i)) : H = ⊤ := by
  classical
  letI := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let reindex : (∀ i, A i) →* (∀ j : Fin (Fintype.card I), A (e.symm j)) :=
    { toFun := fun g j => g (e.symm j)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hreindex : Function.Injective reindex := by
    intro x y hxy
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    exact congrFun hxy j
  let J := H.map reindex
  have hJproj : ∀ j, Function.Surjective (fun h : J => h.val j) := by
    intro j a
    obtain ⟨g, hg⟩ := hproj (e.symm j) a
    exact ⟨⟨reindex g, ⟨g, g.property, rfl⟩⟩, hg⟩
  have hJ : J = ⊤ := subdirect_fin_eq_top (Fintype.card I) (fun j => A (e.symm j))
    (fun i j hij => hne (fun heq => hij (e.symm.injective heq))) J hJproj
  apply top_unique
  intro g _
  have hg : reindex g ∈ J := hJ ▸ Subgroup.mem_top (reindex g)
  obtain ⟨x, hx, hxeq⟩ := hg
  exact hreindex hxeq ▸ hx

end Feit.ConductorWidth
