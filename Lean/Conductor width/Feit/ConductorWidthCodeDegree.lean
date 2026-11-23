import Feit.ConductorWidthCodeWidths
import Feit.ConductorWidthBinaryDegree

/-! # Degree of the actual prime-cyclotomic binary product field

Distinct-prime cyclotomic membership and irrationality prove product
independence. Rational squares are the only additional local field input.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open scoped BigOperators
open Monomial

variable {n : ℕ} (z : Fin n → ℂ) (p : Fin n → ℕ)
  (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
  (hmem : ∀ i, z i ∈ cyclotomicField (p i))
  (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ))

include hp hinj hmem hirr

theorem product_irrational (b : Fin n → ZMod 2) (hb : b ≠ 0) :
    binaryProduct z b ∉ (⊥ : IntermediateField ℚ ℂ) := by
  intro hrat
  have hle : IntermediateField.adjoin ℚ {binaryProduct z b} ≤ cyclotomicField 1 := by
    rw [Feit.ConductorWidthProductConductor.cyclotomic_one]
    exact IntermediateField.adjoin_le_iff.mpr (fun x hx =>
      (Set.mem_singleton_iff.mp hx) ▸ hrat)
  have hd := conductor_dvd_cyclotomic_index (by decide : 0 < 1) hle
  rw [binaryProduct_conductor z p hp hinj hmem hirr] at hd
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hb (funext hn)
  have hpdiv : p i ∣ Code.supportProduct p b :=
    Finset.dvd_prod_of_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  exact (hp i).not_dvd_one (dvd_trans hpdiv hd)

theorem degree_productField (B : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ)) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ
      (Set.range fun b : B => binaryProduct z b.val)) = 2 ^ Module.finrank (ZMod 2) B := by
  classical
  letI : NeZero (∏ i, p i) := ⟨(Finset.prod_pos (fun i _ => (hp i).pos)).ne'⟩
  let E := cyclotomicField (∏ i, p i)
  letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois {∏ i, p i} ℚ E
  let f : E →ₐ[ℚ] ℂ :=
    { E.val.toRingHom with commutes' := E.val.toRingHom.map_rat_algebraMap }
  let a : Fin n → E := fun i => ⟨z i,
    cyclotomicField_le_of_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (hmem i)⟩
  have ha : ∀ i, a i ≠ 0 := by
    intro i he
    apply hirr i
    have hz : z i = 0 := congrArg Subtype.val he
    rw [hz]
    exact zero_mem _
  have ha2 : ∀ i, a i ^ 2 ∈ (⊥ : IntermediateField ℚ E) := by
    intro i
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (hsq i)
    exact IntermediateField.mem_bot.mpr ⟨r, Subtype.ext hr⟩
  have hprod (b : Fin n → ZMod 2) :
      ((Feit.ConductorWidthBinaryField.product a b : E) : ℂ) = binaryProduct z b := by
    simp only [Feit.ConductorWidthBinaryField.product, binaryProduct,
      IntermediateField.coe_prod, IntermediateField.coe_pow]
    rfl
  have hword : ∀ b : B, b ≠ 0 →
      Feit.ConductorWidthBinaryField.product a b.val ∉ (⊥ : IntermediateField ℚ E) := by
    intro b hb hrat
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hrat
    apply product_irrational z p hp hinj hmem hirr b.val (fun h => hb (Subtype.ext h))
    apply IntermediateField.mem_bot.mpr
    refine ⟨r, ?_⟩
    have h := congrArg f hr
    rw [f.commutes] at h
    exact h.trans (hprod b)
  let F : IntermediateField ℚ E := IntermediateField.adjoin ℚ
    (Set.range fun b : B => Feit.ConductorWidthBinaryField.product a b.val)
  have hdeg : Module.finrank ℚ F = 2 ^ Module.finrank (ZMod 2) B :=
    Feit.ConductorWidthBinaryField.degree_adjoin_products B a ha ha2 hword
  have hmap : F.map f = IntermediateField.adjoin ℚ
      (Set.range fun b : B => binaryProduct z b.val) := by
    dsimp only [F]
    rw [IntermediateField.adjoin_map]
    congr 1
    rw [← Set.range_comp']
    congr 1
    funext b
    exact hprod b
  rw [← hmap, ← (IntermediateField.equivMap F f).toLinearEquiv.finrank_eq]
  exact hdeg

end Feit.ConductorWidth.CodeProduct
