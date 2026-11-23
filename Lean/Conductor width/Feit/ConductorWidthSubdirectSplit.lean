import Feit.ConductorWidthSubdirectPi

noncomputable section
namespace Feit.ConductorWidth
universe u

theorem subdirect_first_tail_eq_top {n : ℕ} (A : Fin (n + 1) → Type u)
    [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)]
    (hne : Pairwise (fun i j => ¬ Nonempty (A i ≃* A j)))
    (J : Subgroup (A 0 × (∀ i : Fin n, A i.succ)))
    (hf : Function.Surjective (Prod.fst ∘ J.subtype))
    (hs : Function.Surjective (Prod.snd ∘ J.subtype)) : J = ⊤ := by
  let e : (A 0 × (∀ i : Fin n, A i.succ)) ≃*
      ((∀ i : Fin n, A i.succ) × A 0) := MulEquiv.prodComm
  let K := J.map e.toMonoidHom
  have hKf : Function.Surjective (Prod.fst ∘ K.subtype) := by
    intro x
    obtain ⟨j, hj⟩ := hs x
    exact ⟨⟨e j, ⟨j, j.property, rfl⟩⟩, hj⟩
  have hKs : Function.Surjective (Prod.snd ∘ K.subtype) := by
    intro x
    obtain ⟨j, hj⟩ := hf x
    exact ⟨⟨e j, ⟨j, j.property, rfl⟩⟩, hj⟩
  have hK : K = ⊤ := subdirect_product_eq_top K hKf hKs (fun f =>
    no_surjective_pi_of_nonisomorphic (fun i : Fin n => A i.succ)
      (fun i => hne (Fin.succ_ne_zero i)) f)
  apply top_unique
  intro j _
  have hj : e j ∈ K := hK ▸ Subgroup.mem_top (e j)
  obtain ⟨x, hx, he⟩ := hj
  exact e.injective he ▸ hx

end Feit.ConductorWidth
