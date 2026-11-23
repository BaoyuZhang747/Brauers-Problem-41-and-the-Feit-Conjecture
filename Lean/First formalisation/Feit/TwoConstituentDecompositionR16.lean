import Feit.IsotypicCharacterProjectorR2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A character which is the sum of two distinct irreducible characters has
an actual product decomposition. The two embeddings come from character
orthogonality; the literal character projector separates their images. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TwoConstituentDecompositionR16
open Representation IsotypicCharacterProjectorR2

variable {G V W Z : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
  (τ : Representation ℂ G Z) [IsIrreducible σ] [IsIrreducible τ]

theorem hom_finrank (hne : σ.character ≠ τ.character)
    (hchar : ρ.character = fun g => σ.character g + τ.character g) :
    Module.finrank ℂ (IntertwiningMap σ ρ) = 1 := by
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hself : Nonempty (Equiv σ σ) := ⟨.refl σ⟩
  have hcross : ¬ Nonempty (Equiv σ τ) := by
    rintro ⟨e⟩
    exact hne (char_iso e)
  have hs := char_orthonormal σ σ
  have ht := char_orthonormal τ σ
  simp only [hself, if_pos, Nat.cast_one] at hs
  simp only [if_neg hcross, Nat.cast_zero] at ht
  have hd := card_inv_mul_sum_char_mul_char_eq_finrank σ ρ
  rw [hchar] at hd
  simp only [add_mul, Finset.sum_add_distrib, mul_add] at hd
  rw [hs, ht, add_zero] at hd
  exact_mod_cast hd.symm

def sumEmbedding (f : IntertwiningMap σ ρ) (g : IntertwiningMap τ ρ) :
    IntertwiningMap (σ.prod τ) ρ where
  toLinearMap := f.toLinearMap.coprod g.toLinearMap
  isIntertwining' a := by
    apply LinearMap.ext
    intro x
    change f (σ a x.1) + g (τ a x.2) = ρ a (f x.1 + g x.2)
    rw [f.isIntertwining, g.isIntertwining, map_add]

theorem sumEmbedding_injective (hne : σ.character ≠ τ.character)
    (f : IntertwiningMap σ ρ) (hf : f ≠ 0)
    (g : IntertwiningMap τ ρ) (hg : g ≠ 0) :
    Function.Injective (sumEmbedding ρ σ τ f g) := by
  have hfi : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hgi : Function.Injective g := (IsIrreducible.injective_or_eq_zero g).resolve_right hg
  have hself : Nonempty (Equiv σ σ) := ⟨.refl σ⟩
  have hcross : ¬ Nonempty (Equiv σ τ) := by
    rintro ⟨e⟩
    exact hne (char_iso e)
  have hpf (w : W) : operator σ ρ (f w) = f w := by
    have h := LinearMap.congr_fun (operator_natural σ σ ρ f) w
    simpa only [LinearMap.comp_apply, operator_on_irreducible,
      if_pos hself, Module.End.one_apply, IntertwiningMap.toLinearMap_apply] using h
  have hpg (z : Z) : operator σ ρ (g z) = 0 := by
    have h := LinearMap.congr_fun (operator_natural σ τ ρ g) z
    simpa only [LinearMap.comp_apply, operator_on_irreducible,
      if_neg hcross, LinearMap.zero_apply, map_zero, IntertwiningMap.toLinearMap_apply] using h
  intro x y hxy
  change f x.1 + g x.2 = f y.1 + g y.2 at hxy
  have h := congrArg (operator σ ρ) hxy
  simp only [map_add, hpf, hpg, add_zero] at h
  have hx : x.1 = y.1 := hfi h
  have hy : x.2 = y.2 := hgi (add_left_cancel (by simpa only [hx] using hxy))
  exact Prod.ext hx hy

theorem nonempty_product_equiv (hne : σ.character ≠ τ.character)
    (hchar : ρ.character = fun g => σ.character g + τ.character g) :
    Nonempty (Equiv (σ.prod τ) ρ) := by
  have hdσ := hom_finrank ρ σ τ hne hchar
  have hcτ : ρ.character = fun g => τ.character g + σ.character g := by
    simpa only [add_comm] using hchar
  have hdτ := hom_finrank ρ τ σ (Ne.symm hne) hcτ
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
    (show 0 < Module.finrank ℂ (IntertwiningMap σ ρ) by rw [hdσ]; exact Nat.zero_lt_one)
  obtain ⟨g, hg⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
    (show 0 < Module.finrank ℂ (IntertwiningMap τ ρ) by rw [hdτ]; exact Nat.zero_lt_one)
  have hi := sumEmbedding_injective ρ σ τ hne f hf g hg
  have hdim : Module.finrank ℂ (W × Z) = Module.finrank ℂ V := by
    rw [Module.finrank_prod]
    have h := congrFun hchar 1
    simp only [char_one] at h
    exact_mod_cast h.symm
  exact ⟨(sumEmbedding ρ σ τ f g).ofBijective
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩⟩

end Feit.TwoConstituentDecompositionR16
