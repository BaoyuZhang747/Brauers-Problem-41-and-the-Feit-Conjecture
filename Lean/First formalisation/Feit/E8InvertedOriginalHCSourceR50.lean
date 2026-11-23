import Feit.E8InvertedOriginalHCLabelsR50
import Feit.E8InvertedOriginalSeriesR50

/-! The original full HC commutant constructs the actual Source characters.
Only the same induced representations, full simple-factor decompositions,
original support interpretation, universal HC uniqueness, mandatory rational
series inclusion, and independent Jordan labels are inputs. The actual
character map, injection, occurrence and support coverage are derived.
No target rational-series exhaustion is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalHCSourceR50
open Representation StandardMatrixProductCornerR2
open RepresentationIdempotentCornerR2 MatrixProductRangeIrreducibilityR2
open OriginalHCSeriesExhaustionR50

variable {G I T FullLabel : Type} [Group G] [Fintype G]
  (Label : I → Type) [∀ i, Fintype (Label i)] [∀ i, DecidableEq (Label i)]
  (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]
  (rho : ∀ i, Representation ℂ G (V i))
  (n : ∀ i, Label i → Type)
  [∀ i l, Fintype (n i l)] [∀ i l, DecidableEq (n i l)]
  (full : ∀ i, MatrixProduct (K := ℂ) (n i) ≃ₐ[ℂ] IntertwiningMap (rho i) (rho i))
  (coordinate : ∀ i l, n i l)

/-- The returned labels retain their exact original matrix-range models,
so subsequent positive-specialization inputs can bind the same factors. -/
theorem exists_original_source
    (series : Set (Irr G)) (support : I → T)
    (hSupport : Function.Injective support) (hc : T → Set (Irr G))
    (hUnique : ∀ s t chi, chi ∈ hc s → chi ∈ hc t → s=t)
    (hHC : ∀ i (chi : Irr G), characterInnerProduct (rho i).character (chi : G → ℂ) ≠ 0 ↔
      chi ∈ hc (support i))
    (hInclusion : ∀ i chi, chi ∈ hc (support i) → chi ∈ series)
    (jordan : series ≃ FullLabel) :
    ∃ P : Source G I Label FullLabel,
      P.series=series ∧ (∀ i, P.hc i=hc (support i)) ∧
      (∀ i l, Nonempty (Representation.Equiv (P.character i l).realization.representation
        (rangeRepresentation (rho i) (imageIdempotent (n i) (rho i) (full i) l (coordinate i l))))) ∧
      (∀ i chi, chi ∈ hc (support i) ↔ ∃! l, P.character i l=chi) := by
  classical
  have hex (i : I) := E8InvertedOriginalHCLabelsR50.exists_irr_labels
    (n i) (rho i) (full i) (coordinate i)
  choose chars hinj hmodels hcover using hex
  have hocc (i : I) (chi : Irr G) :
      characterInnerProduct (rho i).character (chi : G → ℂ) ≠ 0 ↔
        ∃! l, chars i l=chi := by
    rw [characterInnerProduct_comm]
    have h := characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      chi.realization.representation (rho i)
    change (characterInnerProduct chi.realization.character (rho i).character ≠ 0 ↔ _) at h
    rw [Irr.realization_character] at h
    exact h.trans (hcover i chi)
  let P : Source G I Label FullLabel := {
    series := series
    hc := fun i => hc (support i)
    character := chars
    in_support := fun i l => (hHC i (chars i l)).mp
      ((hocc i (chars i l)).mpr ⟨l,rfl,fun j hj => hinj i hj⟩)
    in_series := fun i l => hInclusion i (chars i l)
      ((hHC i (chars i l)).mp
        ((hocc i (chars i l)).mpr ⟨l,rfl,fun j hj => hinj i hj⟩))
    distinct := hinj
    separate := E8InvertedOriginalSeriesR50.support_separation support hSupport hc hUnique
    jordan := jordan }
  refine ⟨P,rfl,fun _ => rfl,hmodels,?_⟩
  intro i chi
  exact (hHC i chi).symm.trans (hocc i chi)

set_option pp.maxSteps 20000 in
#check exists_original_source
end Feit.E8InvertedOriginalHCSourceR50
