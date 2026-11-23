import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.Perm.Basic

/-! An actual action preserving an unordered pair gives an action on two
labels. Equal pair entries cause no extra hypothesis: their label action is
chosen trivial. Every element fixing the first entry has trivial label action. -/
noncomputable section
open scoped Classical
namespace Feit.InvariantPairActionR13

variable {H X : Type*} [Group H]

def label (x y : X) (b : Bool) : X := if b then y else x

def pairPerm (f : X → X) (x : X) : Equiv.Perm Bool :=
  if f x = x then 1 else Equiv.swap false true

theorem label_injective (x y : X) (hne : x ≠ y) :
    Function.Injective (label x y) := by
  intro b c h
  cases b <;> cases c <;> simp_all [label]

theorem pairPerm_label (f : X → X) (x y : X)
    (hp : (f x = x ∧ f y = y) ∨ (f x = y ∧ f y = x)) (b : Bool) :
    f (label x y b) = label x y (pairPerm f x b) := by
  rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · cases b <;> simp [label, pairPerm, h0, h1]
  · by_cases he : x = y
    · have hf : f x = x := h0.trans he.symm
      have hy : f y = y := h1.trans he
      cases b <;> simp [label, pairPerm, hf, hy]
    · have hf : f x ≠ x := by rw [h0]; exact Ne.symm he
      rw [show pairPerm f x = Equiv.swap false true from if_neg hf]
      cases b <;> simp [label, h0, h1]

theorem exists_action (act : H → X → X)
    (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (x y : X)
    (hp : ∀ h, (act h x = x ∧ act h y = y) ∨
      (act h x = y ∧ act h y = x)) :
    ∃ s : H →* Equiv.Perm Bool,
      (∀ h b, act h (label x y b) = label x y (s h b)) ∧
      (∀ h, act h x = x → s h = 1) := by
  let s : H →* Equiv.Perm Bool :=
    { toFun := fun h => pairPerm (act h) x
      map_one' := by simp [pairPerm, h1]
      map_mul' := by
        intro g h
        by_cases he : x = y
        · have hf (z : H) : act z x = x := by
            rcases hp z with hz | hz
            · exact hz.1
            · exact hz.1.trans he.symm
          simp [pairPerm, hf]
        · apply Equiv.ext
          intro b
          apply label_injective x y he
          change label x y (pairPerm (act (g * h)) x b) =
            label x y (pairPerm (act g) x (pairPerm (act h) x b))
          rw [← pairPerm_label _ _ _ (hp (g * h)),
            ← pairPerm_label _ _ _ (hp g), ← pairPerm_label _ _ _ (hp h)]
          exact hmul g h (label x y b) }
  refine ⟨s, ?_, ?_⟩
  · intro h b
    exact pairPerm_label (act h) x y (hp h) b
  · intro h hh
    change pairPerm (act h) x = 1
    simp only [pairPerm, if_pos hh]

theorem exists_subgroup_action {G : Type*} [Group G]
    (a : H →* MulAut G) (P Q U W : Subgroup G)
    (hp : ∀ h,
      (P.map (a h).toMonoidHom = P ∧ U.map (a h).toMonoidHom = U ∧
        Q.map (a h).toMonoidHom = Q ∧ W.map (a h).toMonoidHom = W) ∨
      (P.map (a h).toMonoidHom = Q ∧ U.map (a h).toMonoidHom = W ∧
        Q.map (a h).toMonoidHom = P ∧ W.map (a h).toMonoidHom = U)) :
    ∃ s : H →* Equiv.Perm Bool,
      (∀ h, P.map (a h).toMonoidHom = if s h false then Q else P) ∧
      (∀ h, U.map (a h).toMonoidHom = if s h false then W else U) ∧
      (∀ h, P.map (a h).toMonoidHom = P →
        U.map (a h).toMonoidHom = U → s h = 1) := by
  let act (h : H) (z : Subgroup G × Subgroup G) :=
    (z.1.map (a h).toMonoidHom, z.2.map (a h).toMonoidHom)
  have hone (z : Subgroup G × Subgroup G) : act 1 z = z := by
    have hm (S : Subgroup G) : S.map (a 1).toMonoidHom = S := by
      rw [map_one]
      change S.map (MonoidHom.id G) = S
      exact Subgroup.map_id S
    exact Prod.ext (hm z.1) (hm z.2)
  have hmul (g h : H) (z : Subgroup G × Subgroup G) :
      act (g * h) z = act g (act h z) := by
    have hm (S : Subgroup G) : S.map (a (g * h)).toMonoidHom =
        (S.map (a h).toMonoidHom).map (a g).toMonoidHom := by
      rw [Subgroup.map_map]
      congr 1
      ext x
      change a (g * h) x = a g (a h x)
      rw [map_mul]
      rfl
    exact Prod.ext (hm z.1) (hm z.2)
  have hpair (h : H) :
      (act h (P, U) = (P, U) ∧ act h (Q, W) = (Q, W)) ∨
      (act h (P, U) = (Q, W) ∧ act h (Q, W) = (P, U)) := by
    rcases hp h with ⟨hP, hU, hQ, hW⟩ | ⟨hP, hU, hQ, hW⟩
    · exact Or.inl ⟨Prod.ext hP hU, Prod.ext hQ hW⟩
    · exact Or.inr ⟨Prod.ext hP hU, Prod.ext hQ hW⟩
  obtain ⟨s, hs, hfix⟩ := exists_action act hone hmul (P, U) (Q, W) hpair
  have hv (h : H) : act h (P, U) = if s h false then (Q, W) else (P, U) :=
    hs h false
  refine ⟨s, ?_, ?_, ?_⟩
  · intro h
    simpa only [apply_ite] using congrArg Prod.fst (hv h)
  · intro h
    simpa only [apply_ite] using congrArg Prod.snd (hv h)
  · intro h hP hU
    exact hfix h (Prod.ext hP hU)

end Feit.InvariantPairActionR13
