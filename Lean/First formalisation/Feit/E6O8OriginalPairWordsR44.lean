import Feit.E6O8OriginalSupplementR44

/-! Actual field/graph words and the original regular-Levi Lang
factorization supply the two remaining supplement inputs. Pure words
lie only in P, not necessarily in the original chi actor. The actual
actor's field/graph image is contained in the subgroup they generate.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6O8OriginalPairWordsR44
open RegularSemilinearExtensionR8 E6O8OriginalFullActorR44

variable {N0 V E : Type} [Group N0] [Group V] [Group E]
  (j : N0 →* V) (c : V →* MulAut N0) (rho : E →* MulAut V)
  (b : E →* MulAut N0) (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))

theorem regular_kernel_from_lang (L : Subgroup V)
    (hfactor : ∀ v : V, ∃ n : N0, ∃ l ∈ L, v = j n * l) :
    (SemidirectProduct.rightHom : (V ⋊[rho] E) →* E).ker ≤
      (special j rho).range ⊔ L.map SemidirectProduct.inl := by
  intro x hx
  have hr : x.right = 1 := hx
  have he : x = SemidirectProduct.inl x.left := by
    ext
    · rfl
    · exact hr
  obtain ⟨n, l, hl, hv⟩ := hfactor x.left
  rw [he, hv, map_mul]
  exact ((special j rho).range ⊔ L.map SemidirectProduct.inl).mul_mem
    ((show (special j rho).range ≤ (special j rho).range ⊔ L.map SemidirectProduct.inl from le_sup_left)
      (show SemidirectProduct.inl (j n) ∈ (special j rho).range from ⟨n, rfl⟩))
    ((show L.map SemidirectProduct.inl ≤ (special j rho).range ⊔ L.map SemidirectProduct.inl from le_sup_right)
      (show SemidirectProduct.inl l ∈ L.map SemidirectProduct.inl from ⟨l, hl, rfl⟩))

theorem original_pair_words_lift (chi : Irr N0) (P : Subgroup (V ⋊[rho] E))
    (gammaWord fieldWord : V ⋊[rho] E)
    (hgamma : gammaWord ∈ P) (hfield : fieldWord ∈ P)
    (himage : (actor j c rho b hj hc hb chi).map SemidirectProduct.rightHom ≤
      Subgroup.closure {gammaWord.right, fieldWord.right}) :
    ∀ a ∈ actor j c rho b hj hc hb chi,
      ∃ delta ∈ P, delta.right = a.right := by
  have hwords : Subgroup.closure {gammaWord.right, fieldWord.right} ≤
      P.map SemidirectProduct.rightHom := by
    apply (Subgroup.closure_le _).2
    intro e he
    rcases Set.mem_insert_iff.mp he with he | he
    · subst e
      exact ⟨gammaWord, hgamma, rfl⟩
    · have he' : e = fieldWord.right := Set.mem_singleton_iff.mp he
      subst e
      exact ⟨fieldWord, hfield, rfl⟩
  intro a ha
  exact hwords (himage (show a.right ∈
    (actor j c rho b hj hc hb chi).map SemidirectProduct.rightHom from ⟨a, ha, rfl⟩))

end Feit.E6O8OriginalPairWordsR44
