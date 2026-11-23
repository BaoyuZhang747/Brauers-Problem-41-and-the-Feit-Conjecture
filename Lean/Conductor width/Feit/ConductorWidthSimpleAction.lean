import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Action.Faithful

/-! An elementary simplicity criterion, with literal transporter hypotheses.
It avoids any classification theorem or assumption of primitive action. -/
noncomputable section
namespace Feit.ConductorWidth

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]

theorem normal_transitive_of_double_transitive (base : X)
    (htrans : ∀ y : X, ∃ g : G, g • base = y)
    (hdouble : ∀ y z : X, y ≠ base → z ≠ base →
      ∃ g : G, g • base = base ∧ g • y = z)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    ∀ y : X, ∃ n : G, n ∈ N ∧ n • base = y := by
  classical
  have hex : ∃ n : G, n ∈ N ∧ n ≠ 1 := by
    by_contra! h
    apply hN
    apply le_antisymm ?_ bot_le
    intro n hn
    exact Subgroup.mem_bot.mpr (h n hn)
  obtain ⟨n, hn, hn1⟩ := hex
  have hm : ∃ z : X, n • z ≠ z := by
    by_contra! h
    apply hn1
    apply eq_of_smul_eq_smul (α := X)
    intro z
    simpa using h z
  obtain ⟨z, hz⟩ := hm
  obtain ⟨k, hk⟩ := htrans z
  let c : G := k⁻¹ * n * k
  have hc : c ∈ N := by
    simpa [c] using (inferInstance : N.Normal).conj_mem n hn k⁻¹
  have hcb : c • base ≠ base := by
    intro he
    apply hz
    have hh := congrArg (fun x : X => k • x) he
    simpa [c, mul_smul, hk] using hh
  intro y
  by_cases hy : y = base
  · subst y
    exact ⟨1, N.one_mem, one_smul G base⟩
  obtain ⟨t, ht, hty⟩ := hdouble (c • base) y hcb hy
  refine ⟨t * c * t⁻¹, (inferInstance : N.Normal).conj_mem c hc t, ?_⟩
  have hti : t⁻¹ • base = base := by
    have hh := congrArg (fun x : X => t⁻¹ • x) ht
    simpa using hh.symm
  simpa [mul_smul, hti] using hty

theorem simple_of_double_transitive_roots [Nontrivial G] (base : X)
    (htrans : ∀ y : X, ∃ g : G, g • base = y)
    (hdouble : ∀ y z : X, y ≠ base → z ≠ base →
      ∃ g : G, g • base = base ∧ g • y = z)
    (A : Subgroup G) (hA : IsMulCommutative A)
    (hstab : MulAction.stabilizer G base ≤ Subgroup.normalizer (A : Set G))
    (hgen : Subgroup.normalClosure (A : Set G) = ⊤)
    (hperfect : commutator G = ⊤) : IsSimpleGroup G := by
  classical
  constructor
  intro N hN
  letI : N.Normal := hN
  by_cases hb : N = ⊥
  · exact Or.inl hb
  right
  have hnt := normal_transitive_of_double_transitive base htrans hdouble N hb
  have hsup : N ⊔ A = ⊤ := by
    apply top_unique
    rw [← hgen]
    change Subgroup.closure (Group.conjugatesOfSet (A : Set G)) ≤ N ⊔ A
    apply (Subgroup.closure_le (N ⊔ A)).2
    intro x hx
    obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hax
    obtain ⟨n, hn, hng⟩ := hnt (g • base)
    let k : G := n⁻¹ * g
    have hk : k ∈ MulAction.stabilizer G base := by
      change (n⁻¹ * g) • base = base
      rw [mul_smul, ← hng, inv_smul_smul]
    have hka : k * a * k⁻¹ ∈ A :=
      ((Subgroup.mem_normalizer_iff.mp (hstab hk)) a).mp ha
    have hn' : n ∈ N ⊔ A := (show N ≤ N ⊔ A from le_sup_left) hn
    have ha' : k * a * k⁻¹ ∈ N ⊔ A := (show A ≤ N ⊔ A from le_sup_right) hka
    have hall := (N ⊔ A).mul_mem ((N ⊔ A).mul_mem hn' ha')
      ((N ⊔ A).inv_mem hn')
    convert hall using 1 <;> simp [k, mul_assoc]
  have hc := Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup hA
  rw [hperfect] at hc
  exact top_unique hc

end Feit.ConductorWidth
