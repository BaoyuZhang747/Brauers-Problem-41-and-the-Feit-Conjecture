import Feit.F4OriginalPrincipalInterfacesR29
import Feit.MatrixComponentInertiaConverseR20

/-! The original principal-series character selects its actual unique flag
block. For that same block, covariance identifies operator commutation with
character inertia; no block or constituent equivalence is supplied. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalConstituentBlockR30
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open RationalHeckeCornerR2 StandardMatrixProductCornerR2 MatrixComponentRangeR14
open RepresentationIdempotentCornerR2 MatrixProductRangeIrreducibilityR2

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)

theorem exists_unique_block (chi : Irr (fixed sigma (2 * f)))
    (hchi : Principal sigma f hr D chi) :
    ∃! i, Nonempty (Representation.Equiv chi.realization.representation
        (rangeRepresentation (complexFlag sigma f hr D)
          (imageIdempotent n (complexFlag sigma f hr D)
            (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full)
            i (H.coordinate i)))) ∧
      ∀ (a : MulAut (fixed sigma (2 * f)))
        (T : (Module.End ℂ (ℂ ⊗[ℚ] (Flag sigma f hr D → ℚ)))ˣ),
        (∀ g, T.val * complexFlag sigma f hr D g * T.inv =
          complexFlag sigma f hr D (a g)) →
        (Commute T.val (component n (complexFlag sigma f hr D)
          (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full)
          i 1).toLinearMap ↔ ∀ g, chi (a g) = chi g) := by
  letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
  have hocc : characterInnerProduct chi.realization.representation.character
      (complexFlag sigma f hr D).character ≠ 0 := by
    change characterInnerProduct chi.realization.character
      (complexFlag sigma f hr D).character ≠ 0
    rw [chi.realization_character, characterInnerProduct_comm]
    exact hchi
  obtain ⟨u, hu⟩ :=
    (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      chi.realization.representation (complexFlag sigma f hr D)).mp hocc
  obtain ⟨i, hi, huniq⟩ :=
    MatrixProductConstituentEnumerationR2.existsUnique_equivalent_range
      n (complexFlag sigma f hr D)
      (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full)
      H.coordinate chi.realization.representation u hu
  refine ⟨i, ⟨hi, ?_⟩, ?_⟩
  · intro a T hT
    exact MatrixComponentInertiaConverseR20.unit_component_commutes_iff
      (complexFlag sigma f hr D) chi n
      (matrixDecomposition n H.decomposition (complexFlag sigma f hr D) H.full)
      H.coordinate u hu i hi a T hT
  · intro i' hi'
    exact huniq i' hi'.1

end Feit.F4OriginalConstituentBlockR30
