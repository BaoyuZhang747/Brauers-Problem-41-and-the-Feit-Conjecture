import Feit.B2RationalSplitModelInputR30
import Feit.MatrixProductSimpleActionR27
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The action on the five simple labels follows from the SAME rational
split dictionary and a literal swap of its two Hecke generators. No label
permutation, explicit two-dimensional matrices, or normalized implementer
is supplied. The original group/Hom attachment remains a separate caller. -/
noncomputable section
namespace Feit.B2SimpleGeneratorSwapR30
open B2RationalSplitModelInputR30 MatrixProductSimpleActionR27
open scoped Matrix

abbrev Index (i : Label) := Fin (size i)
abbrev Column (i : Label) := Index i → ℚ

def split {Q : ℚ} (h : Input Q) : Hecke Q ≃ₐ[ℚ] Model := Classical.choose h

abbrev gen (Q : ℚ) (i : Fin 2) : Hecke Q :=
  CoxeterHeckePresentationR2.generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i

theorem split_generator_values {Q : ℚ} (h : Input Q) (a b : Bool) :
    split h (gen Q 0) (.inl (a, b)) (0 : Fin 1) (0 : Fin 1) = scalarValue Q a ∧
    split h (gen Q 1) (.inl (a, b)) (0 : Fin 1) (0 : Fin 1) = scalarValue Q b :=
  Classical.choose_spec h a b

def swapLabel : Label → Label
  | .inl (a, b) => .inl (b, a)
  | .inr u => .inr u

theorem swapLabel_square (i : Label) : swapLabel (swapLabel i) = i := by
  cases i with
  | inl p => cases p; rfl
  | inr u => rfl

theorem column_finrank (i : Label) : Module.finrank ℚ (Column i) = size i := by
  simp [Column, Index, Module.finrank_pi]

theorem scalarValue_injective {Q : ℚ} (hQ : Q ≠ -1) :
    Function.Injective (scalarValue Q) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [scalarValue]

variable {Q : ℚ} (h : Input Q)
  {V : Type*} [AddCommGroup V] [Module ℚ V] [Nontrivial V]

def HasLabel (ρ : Hecke Q →ₐ[ℚ] Module.End ℚ V) (i : Label) : Prop :=
  ∃ E : Column i ≃ₗ[ℚ] V, ∀ x v, E (split h x i *ᵥ v) = ρ x (E v)

theorem existsUnique_simple_label (ρ : Hecke Q →ₐ[ℚ] Module.End ℚ V)
    (hρ : IsSimpleAction ρ) : ∃! i : Label, HasLabel h ρ i := by
  let R : Model →ₐ[ℚ] Module.End ℚ V := ρ.comp (split h).symm.toAlgHom
  have hR : IsSimpleAction R := by
    intro P hP
    apply hρ P
    intro x v hv
    simpa [R] using hP (split h x) v hv
  obtain ⟨i, ⟨E, hE⟩, hi⟩ := existsUnique_column_equivalence Index R hR
  refine ⟨i, ⟨E, ?_⟩, ?_⟩
  · intro x v
    simpa [R] using hE (split h x) v
  · rintro j ⟨F, hF⟩
    apply hi j
    refine ⟨F, ?_⟩
    intro M v
    simpa [R] using hF ((split h).symm M) v

private theorem scalar_action (ρ : Hecke Q →ₐ[ℚ] Module.End ℚ V)
    (a b : Bool) (E : Column (.inl (a, b)) ≃ₗ[ℚ] V)
    (hE : ∀ x v, E (split h x (.inl (a, b)) *ᵥ v) = ρ x (E v))
    (x : Hecke Q) (v : V) :
    ρ x v = split h x (.inl (a, b)) (0 : Fin 1) (0 : Fin 1) • v := by
  have hsingle (M : Matrix (Fin 1) (Fin 1) ℚ) (w : Fin 1 → ℚ) :
      M *ᵥ w = M (0 : Fin 1) (0 : Fin 1) • w := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  have hmv : split h x (.inl (a, b)) *ᵥ E.symm v =
      split h x (.inl (a, b)) (0 : Fin 1) (0 : Fin 1) • E.symm v :=
    hsingle (split h x (.inl (a, b))) (E.symm v)
  have hh := hE x (E.symm v)
  rw [hmv, map_smul, E.apply_symm_apply] at hh
  exact hh.symm

theorem simple_pullback (θ : Hecke Q ≃ₐ[ℚ] Hecke Q)
    (ρ : Hecke Q →ₐ[ℚ] Module.End ℚ V) (hρ : IsSimpleAction ρ) :
    IsSimpleAction (ρ.comp θ.toAlgHom) := by
  intro P hP
  apply hρ P
  intro x v hv
  simpa using hP (θ.symm x) v hv

theorem twisted_label_unique (hQ : Q ≠ -1)
    (θ : Hecke Q ≃ₐ[ℚ] Hecke Q)
    (h0 : θ (gen Q 0) = gen Q 1) (h1 : θ (gen Q 1) = gen Q 0)
    (ρ : Hecke Q →ₐ[ℚ] Module.End ℚ V) (i j : Label)
    (hi : HasLabel h ρ i) (hj : HasLabel h (ρ.comp θ.toAlgHom) j) :
    j = swapLabel i := by
  obtain ⟨E, hE⟩ := hi
  obtain ⟨F, hF⟩ := hj
  have hdim : size i = size j := (column_finrank i).symm.trans
    ((E.trans F.symm).finrank_eq.trans (column_finrank j))
  cases i with
  | inr u =>
    cases j with
    | inl p => simp [size] at hdim
    | inr v => cases u; cases v; rfl
  | inl p =>
    cases j with
    | inr u => simp [size] at hdim
    | inl q =>
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have ht0 := scalar_action h (ρ.comp θ.toAlgHom) c d F hF (gen Q 0) v
      have ht1 := scalar_action h (ρ.comp θ.toAlgHom) c d F hF (gen Q 1) v
      have ho0 := scalar_action h ρ a b E hE (gen Q 0) v
      have ho1 := scalar_action h ρ a b E hE (gen Q 1) v
      change ρ (θ (gen Q 0)) v = _ at ht0
      change ρ (θ (gen Q 1)) v = _ at ht1
      rw [h0, (split_generator_values h c d).1] at ht0
      rw [h1, (split_generator_values h c d).2] at ht1
      rw [(split_generator_values h a b).1] at ho0
      rw [(split_generator_values h a b).2] at ho1
      have hc : c = b := scalarValue_injective hQ
        (smul_left_injective ℚ hv (ht0.symm.trans ho1))
      have hd : d = a := scalarValue_injective hQ
        (smul_left_injective ℚ hv (ht1.symm.trans ho0))
      subst c; subst d; rfl

theorem twisted_label_exists (hQ : Q ≠ -1)
    (θ : Hecke Q ≃ₐ[ℚ] Hecke Q)
    (h0 : θ (gen Q 0) = gen Q 1) (h1 : θ (gen Q 1) = gen Q 0)
    (ρ : Hecke Q →ₐ[ℚ] Module.End ℚ V) (hρ : IsSimpleAction ρ)
    (i : Label) (hi : HasLabel h ρ i) :
    HasLabel h (ρ.comp θ.toAlgHom) (swapLabel i) := by
  obtain ⟨j, hj, _⟩ := existsUnique_simple_label h (ρ.comp θ.toAlgHom)
    (simple_pullback θ ρ hρ)
  have hji := twisted_label_unique h hQ θ h0 h1 ρ i j hi hj
  exact hji ▸ hj

theorem fixed_iff_label_fixed (hQ : Q ≠ -1)
    (θ : Hecke Q ≃ₐ[ℚ] Hecke Q)
    (h0 : θ (gen Q 0) = gen Q 1) (h1 : θ (gen Q 1) = gen Q 0)
    (ρ : Hecke Q →ₐ[ℚ] Module.End ℚ V) (hρ : IsSimpleAction ρ)
    (i : Label) (hi : HasLabel h ρ i) :
    (∃ T : V ≃ₗ[ℚ] V, ∀ x v, T (ρ x v) = ρ (θ x) (T v)) ↔
      swapLabel i = i := by
  obtain ⟨E, hE⟩ := hi
  constructor
  · rintro ⟨T, hT⟩
    have hj : HasLabel h (ρ.comp θ.toAlgHom) i := by
      refine ⟨E.trans T, ?_⟩
      intro x v
      change T (E (split h x i *ᵥ v)) = ρ (θ x) (T (E v))
      rw [hE, hT]
    exact (twisted_label_unique h hQ θ h0 h1 ρ i i ⟨E, hE⟩ hj).symm
  · intro hfixed
    have hj : HasLabel h (ρ.comp θ.toAlgHom) i := by
      rw [← hfixed]
      exact twisted_label_exists h hQ θ h0 h1 ρ hρ i ⟨E, hE⟩
    obtain ⟨F, hF⟩ := hj
    refine ⟨E.symm.trans F, ?_⟩
    intro x v
    have hh := hE x (E.symm v)
    rw [E.apply_symm_apply] at hh
    have hh' := congrArg E.symm hh
    rw [E.symm_apply_apply] at hh'
    change F (E.symm (ρ x v)) = ρ (θ x) (F (E.symm v))
    rw [← hh', hF]
    rfl

theorem scalar_fixed_iff (a b : Bool) :
    swapLabel (.inl (a, b)) = .inl (a, b) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem two_dimensional_fixed : swapLabel (.inr ()) = .inr () := rfl

theorem mixed_scalar_exchanged :
    swapLabel (.inl (false, true)) = .inl (true, false) ∧
    swapLabel (.inl (true, false)) = .inl (false, true) := ⟨rfl, rfl⟩

end Feit.B2SimpleGeneratorSwapR30
