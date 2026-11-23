import Feit.HeckeA4PairActionR19

/-! The stated swap-opposition labeling on two A4 blocks preserves the SAME
Coxeter matrix. The block identities and both label-action laws are retained;
this does not construct their attachment to an original E8 root system. -/
namespace Feit.HeckeA4PairDiagramCompatibilityR21

theorem matrix_preserved {ι : Type*} (M : CoxeterMatrix ι)
    (ell : (Fin 4 ⊕ Fin 4) ≃ ι)
    (hleft : ∀ i j : Fin 4,
      M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
    (hright : ∀ i j : Fin 4,
      M (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j)
    (hcross : ∀ i j : Fin 4, M (ell (Sum.inl i)) (ell (Sum.inr j)) = 2)
    (tau : Equiv.Perm ι)
    (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
    (htauLeft : ∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev))
    (a b : ι) : M (tau a) (tau b) = M a b := by
  obtain ⟨i, rfl⟩ := ell.surjective a
  obtain ⟨j, rfl⟩ := ell.surjective b
  rcases i with i | i <;> rcases j with j | j
  · rw [htauLeft, htauLeft, hright, hleft,
      HeckeA4PairActionR19.a4_reverse_matrix]
  · rw [htauLeft, htau,
      M.symmetric (ell (Sum.inr i.rev)) (ell (Sum.inl j)), hcross, hcross]
  · rw [htau, htauLeft, hcross,
      M.symmetric (ell (Sum.inr i)) (ell (Sum.inl j)), hcross]
  · rw [htau, htau, hleft, hright]

end Feit.HeckeA4PairDiagramCompatibilityR21
