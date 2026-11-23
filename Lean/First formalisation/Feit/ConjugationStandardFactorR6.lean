import Feit.LiftedPairFactorizationR6

/-! Retain the actual ambient standard-action factor. If both the resulting
automorphism and its standard part preserve the original lower subgroup,
the inner factor belongs to its actual normalizer. -/

noncomputable section
namespace Feit.ConjugationStandardFactorR6

variable {G : Type*} [Group G] (S : Subgroup (MulAut G))

theorem factor_of_sup (E : MulAut G)
    (hE : E ∈ (MulAut.conj : G →* MulAut G).range ⊔ S) :
    ∃ g : G, ∃ s : S, E=MulAut.conj g*s.val := by
  let F := LiftedPairFactorizationR6.factorSubgroup (MonoidHom.id G)
    Function.injective_id (MulAut.conj : G →* MulAut G) (fun _ _ => rfl) S
  have hinner : (MulAut.conj : G →* MulAut G).range ≤ F := by
    rintro _ ⟨g,rfl⟩
    refine ⟨MulAut.conj g,fun _ => rfl,g,1,?_⟩
    simp
  have hstandard : S ≤ F := by
    intro s hs
    refine ⟨s,fun _ => rfl,1,⟨s,hs⟩,?_⟩
    simp
  obtain ⟨_,_,g,s,he⟩ := (sup_le hinner hstandard) hE
  exact ⟨g,s,he⟩

theorem normalizer_factor (Q : Subgroup G)
    (hS : ∀ s : S, ∀ x : G, s.val x ∈ Q ↔ x ∈ Q)
    (E : MulAut G) (hE : E ∈ (MulAut.conj : G →* MulAut G).range ⊔ S)
    (hQ : ∀ x : G, E x ∈ Q ↔ x ∈ Q) :
    ∃ g : Subgroup.normalizer (Q : Set G), ∃ s : S, E=MulAut.conj g.val*s.val := by
  obtain ⟨g,s,he⟩ := factor_of_sup S E hE
  have hg : g ∈ Subgroup.normalizer (Q : Set G) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    have hx := hQ (s.val.symm x)
    have hs := hS s (s.val.symm x)
    rw [s.val.apply_symm_apply] at hs
    rw [he] at hx
    change g*s.val (s.val.symm x)*g⁻¹ ∈ Q ↔ s.val.symm x ∈ Q at hx
    rw [s.val.apply_symm_apply] at hx
    exact hs.trans hx.symm
  exact ⟨⟨g,hg⟩,s,he⟩

theorem parabolic_factor (Q P : Subgroup G)
    (hnorm : Subgroup.normalizer (Q : Set G)=P)
    (hS : ∀ s : S, ∀ x : G, s.val x ∈ Q ↔ x ∈ Q)
    (E : MulAut G) (hE : E ∈ (MulAut.conj : G →* MulAut G).range ⊔ S)
    (hQ : ∀ x : G, E x ∈ Q ↔ x ∈ Q) :
    ∃ g : P, ∃ s : S, E=MulAut.conj g.val*s.val := by
  obtain ⟨g,s,he⟩ := normalizer_factor S Q hS E hE hQ
  exact ⟨⟨g.val,hnorm ▸ g.property⟩,s,he⟩

end Feit.ConjugationStandardFactorR6
