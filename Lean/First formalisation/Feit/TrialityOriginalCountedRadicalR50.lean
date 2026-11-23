import Feit.TrialityOriginalParabolicCountsR50

/-! Original T3 radical selection with the manuscript's counts derived
internally on the SAME parabolic set. Only ordinary root/chamber/Levi and
rotated-product correspondences are supplied, not count32/2 or a fixed
parabolic/radical outcome. Actual scheme-action attachment remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalCountedRadicalR50
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open TrialityOriginalParabolicCountsR50

variable {A : Type} [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal] (E3 : Subgroup (A ⧸ N))
    (hcover : N ⊔ H=⊤) (a f : ℕ) (hcard : Nat.card E3=3^a)
    {Pbar : Type} [Finite Pbar] [MulAction (actualLower N H E3) Pbar]
    {G : Type*} [Group G]
    (parabolic : Pbar → Subgroup G) (hfaithful : Function.Injective parabolic)
    (iota : (actualNormal N E3).subgroupOf (actualLower N H E3) →* G)
    (hcontains : ∀ (x : Pbar) l, iota l∈parabolic x)
    (hinner : ∀ (l : (actualNormal N E3).subgroupOf (actualLower N H E3))
      (x : Pbar), parabolic ((l : actualLower N H E3) • x)=
        (parabolic x).map (MulAut.conj (iota l)).toMonoidHom)
    {Rad : Type*} [MulAction (actualLower N H E3) Rad]
    (radical : Pbar → Rad)
    (hradical : ∀ (u : actualLower N H E3) (x : Pbar),
      radical (u • x)=u • radical x)

include hcover hcard hfaithful hcontains hinner hradical in
theorem original_a1_stable_radical
    {W C Roots P : Type} [Group W] [Finite C] [Finite Roots] [Finite P]
    [MulAction W C] [MulAction W Roots]
    (simple : C × Fin 4 → Roots)
    (hcov : ∀ (w : W) (c : C) (i : Fin 4), simple (w • c,i)=w • simple (c,i))
    (htrans : ∀ r t : Roots, ∃ w : W, w • r=t)
    (hC : Nat.card C=192) (hRoots : Nat.card Roots=24) (r negR : Roots)
    (eLevi : P × Fin 2 ≃ rootIncidence simple r ⊕ rootIncidence simple negR)
    (eProduct : Pbar ≃ (Fin f → P)) :
    ∃ x : Pbar, (∀ u : actualLower N H E3, u • x=x) ∧
      ∀ u : actualLower N H E3, u • radical x=radical x := by
  have hcount := original_a1_rotated_count simple hcov htrans hC hRoots r negR
    eLevi f eProduct
  exact TrialityOriginalPrimaryRadicalR50.original_stable_radical
    N H E3 hcover a f hcard (Or.inl hcount)
    parabolic hfaithful iota hcontains hinner radical hradical

include hcover hcard hfaithful hcontains hinner hradical in
theorem original_a1three_stable_radical {P : Type}
    (eRay : P ≃ LineRay) (eProduct : Pbar ≃ (Fin f → P)) :
    ∃ x : Pbar, (∀ u : actualLower N H E3, u • x=x) ∧
      ∀ u : actualLower N H E3, u • radical x=radical x := by
  have hcount := original_a1three_rotated_count eRay f eProduct
  exact TrialityOriginalPrimaryRadicalR50.original_stable_radical
    N H E3 hcover a f hcard (Or.inr hcount)
    parabolic hfaithful iota hcontains hinner radical hradical

#check original_a1_stable_radical
#check original_a1three_stable_radical
end Feit.TrialityOriginalCountedRadicalR50
