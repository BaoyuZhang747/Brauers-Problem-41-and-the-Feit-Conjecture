import Feit.GroupSchemeNormTransportR12

/-! Extract the rational Levi seed from the SAME special-left source word.
The original regular intersection and full right-coordinate order identify
its power; ordered-norm transport then supplies the prescribed seed. -/
noncomputable section
namespace Feit.TypeARegularNormSeedR36
open LangNormCarrier

/-- The chosen word determines one seed, simultaneously in the rational
Levi, in its exact power equation, and in its original ordered norm. -/
theorem exists_same_word_seed
    {N R Q X : Type*} [Group N] [Group R] [Group Q] [Group X]
    (A : Q →* MulAut R) (B : Q →* MulAut N) (j : N →* R)
    (i : N →* X) (F : X →* X) (q : Q) (g : N) (r : ℕ)
    (L : Subgroup R)
    (hj : ∀ n, j (B q n) = A q (j n))
    (hi : ∀ n, i (B q n) = F (i n))
    (horder : orderOf q = r)
    (hintersection :
      (L.map (SemidirectProduct.inl : R →* R ⋊[A] Q) ⊔
        Subgroup.closure ({(⟨j g, q⟩ : R ⋊[A] Q), ⟨j g, q⟩} : Set (R ⋊[A] Q))) ⊓
          (SemidirectProduct.inl : R →* R ⋊[A] Q).range =
            L.map (SemidirectProduct.inl : R →* R ⋊[A] Q)) :
    ∃ y : L.comap j,
      y.val = twistedProduct (B q).toMonoidHom g r ∧
      (SemidirectProduct.inl : R →* R ⋊[A] Q) (j y.val) =
        (⟨j g, q⟩ : R ⋊[A] Q) ^ r ∧
      i y.val = twistedProduct F (i g) r := by
  let x : R ⋊[A] Q := ⟨j g, q⟩
  let u : N := twistedProduct (B q).toMonoidHom g r
  have hleft : (x ^ r).left = j u := by
    calc
      (x ^ r).left = twistedProduct (A q).toMonoidHom (j g) r := by
        exact semidirect_power_left (A q).toMonoidHom A
          (MonoidHom.id R) q (fun _ => rfl) (j g) r
      _ = j u := (GroupSchemeNormTransportR12.twistedProduct_map
        (B q).toMonoidHom (A q).toMonoidHom j hj g r).symm
  have hright : (x ^ r).right = 1 := by
    change SemidirectProduct.rightHom (x ^ r) = 1
    rw [map_pow]
    exact horder ▸ pow_orderOf_eq_one q
  have hpow : (SemidirectProduct.inl : R →* R ⋊[A] Q) (j u) = x ^ r := by
    apply SemidirectProduct.ext
    · exact hleft.symm
    · exact hright.symm
  have hx : x ∈ L.map (SemidirectProduct.inl : R →* R ⋊[A] Q) ⊔
      Subgroup.closure ({x, x} : Set (R ⋊[A] Q)) :=
    Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  have hmem : (SemidirectProduct.inl : R →* R ⋊[A] Q) (j u) ∈
      L.map (SemidirectProduct.inl : R →* R ⋊[A] Q) := by
    rw [← hintersection]
    refine ⟨?_, ⟨j u, rfl⟩⟩
    rw [hpow]
    exact Subgroup.pow_mem _ hx r
  obtain ⟨l, hl, he⟩ := hmem
  have hu : j u ∈ L := (SemidirectProduct.inl_injective he) ▸ hl
  refine ⟨⟨u, hu⟩, rfl, hpow, ?_⟩
  exact GroupSchemeNormTransportR12.twistedProduct_map
    (B q).toMonoidHom F i hi g r

end Feit.TypeARegularNormSeedR36
