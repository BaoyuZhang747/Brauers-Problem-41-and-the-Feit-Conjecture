import Feit.ConductorWidthPrimitiveSpanProduct
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! For squarefree conductor the actual primitive root is a normal-basis
element. Its full Galois orbit is linearly independent over Q. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth

theorem cyclotomic_zeta_orbit_range (n : ℕ) [NeZero n] :
    Set.range (fun σ : cyclotomicField n ≃ₐ[ℚ] cyclotomicField n =>
      ((σ (IsCyclotomicExtension.zeta n ℚ (cyclotomicField n)) : cyclotomicField n) : ℂ)) =
        {z : ℂ | IsPrimitiveRoot z n} := by
  let K := cyclotomicField n
  let ζ : K := IsCyclotomicExtension.zeta n ℚ K
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ K
  ext z
  constructor
  · rintro ⟨σ, rfl⟩
    exact (hζ.map_of_injective σ.injective).map_of_injective (f := K.val) Subtype.val_injective
  · intro hz
    let w : K := ⟨z, mem_cyclotomicField_of_pow_eq_one hz.pow_eq_one⟩
    have hw : IsPrimitiveRoot w n :=
      IsPrimitiveRoot.of_map_of_injective (f := K.val) hz Subtype.val_injective
    refine ⟨IsCyclotomicExtension.fromZetaAut hw
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)), ?_⟩
    exact congrArg (fun x : K => (x : ℂ))
      (IsCyclotomicExtension.fromZetaAut_spec hw
        (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)))

theorem cyclotomic_zeta_linearIndependent_of_squarefree (n : ℕ) [NeZero n]
    (hn : Squarefree n) :
    LinearIndependent ℚ (fun σ : cyclotomicField n ≃ₐ[ℚ] cyclotomicField n =>
      σ (IsCyclotomicExtension.zeta n ℚ (cyclotomicField n))) := by
  let K := cyclotomicField n
  let ζ : K := IsCyclotomicExtension.zeta n ℚ K
  let v := fun σ : K ≃ₐ[ℚ] K => σ ζ
  letI : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  have hmap : (Submodule.span ℚ (Set.range v)).map K.val.toLinearMap =
      K.toSubalgebra.toSubmodule := by
    rw [Submodule.map_span, ← Set.range_comp]
    change Submodule.span ℚ (Set.range (fun σ : K ≃ₐ[ℚ] K => ((σ ζ : K) : ℂ))) = _
    rw [cyclotomic_zeta_orbit_range]
    exact primitiveSpan_squarefree n hn
  have hspan : (⊤ : Submodule ℚ K) ≤ Submodule.span ℚ (Set.range v) := by
    intro x _
    have hx : (x : ℂ) ∈ (Submodule.span ℚ (Set.range v)).map K.val.toLinearMap := by
      rw [hmap]
      exact x.property
    obtain ⟨y, hy, he⟩ := hx
    have hxy : y = x := Subtype.val_injective he
    exact hxy ▸ hy
  apply linearIndependent_of_top_le_span_of_card_eq_finrank hspan
  simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank ℚ K

end Feit.ConductorWidth
