import Feit.OuterSemidirectCentralizerR38
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Trivial centralizers for outer actions and their product subgroups

The semidirect calculation reuses the exact proved original-group theorem.
All product and subgroup inclusions below retain their actual carriers.
-/

namespace Feit.ConductorWidth

theorem centralizer_semidirect_eq_bot {N Q : Type*} [Group N] [Group Q]
    (φ : Q →* MulAut N) (hc : Subgroup.center N = ⊥)
    (ho : ∀ q, φ q ∈ (MulAut.conj : N →* MulAut N).range → q = 1) :
    Subgroup.centralizer
      ((SemidirectProduct.inl : N →* N ⋊[φ] Q).range : Set (N ⋊[φ] Q)) = ⊥ := by
  rw [OuterSemidirectCentralizerR38.centralizer_normal φ ho, hc, Subgroup.map_bot]

theorem centralizer_binary_semidirect_eq_bot {N : Type*} [Group N]
    (φ : Multiplicative (ZMod 2) →* MulAut N) (hc : Subgroup.center N = ⊥)
    (ho : φ (Multiplicative.ofAdd 1) ∉ (MulAut.conj : N →* MulAut N).range) :
    Subgroup.centralizer
      ((SemidirectProduct.inl : N →* N ⋊[φ] Multiplicative (ZMod 2)).range :
        Set (N ⋊[φ] Multiplicative (ZMod 2))) = ⊥ := by
  apply centralizer_semidirect_eq_bot φ hc
  intro q hq
  have hlt := ZMod.val_lt q.toAdd
  by_cases hzero : q.toAdd.val = 0
  · have heq : q.toAdd = 0 := ZMod.val_injective 2 hzero
    exact congrArg Multiplicative.ofAdd heq
  · have heq : q.toAdd = 1 := by
      apply ZMod.val_injective 2
      change q.toAdd.val = 1
      omega
    have hq1 : q = Multiplicative.ofAdd 1 := congrArg Multiplicative.ofAdd heq
    exact (ho (hq1 ▸ hq)).elim

theorem centralizer_pi_eq_bot {I : Type*} (A : I → Type*) [∀ i, Group (A i)]
    (N : ∀ i, Subgroup (A i))
    (hc : ∀ i, Subgroup.centralizer (N i : Set (A i)) = ⊥) :
    Subgroup.centralizer (Subgroup.pi Set.univ N : Set (∀ i, A i)) = ⊥ := by
  classical
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  funext i
  have hi : g i ∈ Subgroup.centralizer (N i : Set (A i)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    have hmem : Pi.mulSingle i x ∈ Subgroup.pi Set.univ N := by
      intro j _
      by_cases hji : j = i
      · subst j; simpa using hx
      · simp [Pi.mulSingle_eq_of_ne hji]
    have hh := Subgroup.mem_centralizer_iff.mp hg (Pi.mulSingle i x) hmem
    simpa using congrFun hh i
  rw [hc i] at hi
  exact hi

theorem centralizer_subgroupOf_eq_bot {A : Type*} [Group A]
    (N G : Subgroup A) (hNG : N ≤ G)
    (hc : Subgroup.centralizer (N : Set A) = ⊥) :
    Subgroup.centralizer (N.subgroupOf G : Set G) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  apply Subtype.ext
  have hm : (g : A) ∈ Subgroup.centralizer (N : Set A) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    have hh := Subgroup.mem_centralizer_iff.mp hg (⟨x, hNG hx⟩ : G) hx
    exact congrArg Subtype.val hh
  rw [hc] at hm
  exact hm

/-- Any actual subgroup containing the product normal base inherits the
trivial centralizer; no assumption about its quotient is needed. -/
theorem centralizer_product_in_subgroup_eq_bot {I : Type*}
    (A : I → Type*) [∀ i, Group (A i)] (N : ∀ i, Subgroup (A i))
    (G : Subgroup (∀ i, A i)) (hNG : Subgroup.pi Set.univ N ≤ G)
    (hc : ∀ i, Subgroup.centralizer (N i : Set (A i)) = ⊥) :
    Subgroup.centralizer ((Subgroup.pi Set.univ N).subgroupOf G : Set G) = ⊥ :=
  centralizer_subgroupOf_eq_bot _ G hNG (centralizer_pi_eq_bot A N hc)

end Feit.ConductorWidth
