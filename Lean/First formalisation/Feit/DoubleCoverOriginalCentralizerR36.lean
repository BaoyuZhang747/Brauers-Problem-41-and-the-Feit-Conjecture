import Feit.FiniteCyclicPair
import Feit.CentralDefectCentralizerGeometryR2

/-! The literal centralizer in the original index-two cover ambient.
One prescribed noninner conjugation rules out an outer centralizing element.
No semidirect coordinates or desired centralizer equality are assumed. -/
namespace Feit.DoubleCoverOriginalCentralizerR36

variable {E : Type*} [Group E] (T : Subgroup E) [T.Normal]

/-- A centralizing outer element would generate the quotient and make
every ambient automorphism inner, contradicting the prescribed outer action. -/
theorem centralizer_le
    (hindex : Nat.card (E ⧸ T) = 2) (g : E)
    (houter : conjugationAction T g ∉ (MulAut.conj : T →* MulAut T).range) :
    Subgroup.centralizer (T : Set E) ≤ T := by
  intro c hc
  by_contra hcn
  have hg := FiniteCyclicMatching.quotient_generator_of_index_two T c hindex hcn
  have hcover : T ⊔ Subgroup.zpowers c = ⊤ := by
    simpa only [FiniteCyclicCarrier.carrier, bot_sup_eq] using
      FiniteCyclicCarrier.ambient_cover (⊥ : Subgroup E) c T hg
  have he := CentralDefectCentralizerGeometryR2.conjugationImage_eq_inner_of_centralizes_factor
    T (Subgroup.zpowers c) hcover (Subgroup.zpowers_le.mpr hc)
  apply houter
  rw [← he]
  exact ⟨g, rfl⟩

/-- The subgroup used in the published quotient-order table is exactly
the full ambient centralizer, with the original embedding retained. -/
theorem centralizer_eq_embedded_center
    (hindex : Nat.card (E ⧸ T) = 2) (g : E)
    (houter : conjugationAction T g ∉ (MulAut.conj : T →* MulAut T).range) :
    Subgroup.centralizer (T : Set E) = (Subgroup.center T).map T.subtype := by
  have he := CentralDefectCentralizerGeometryR2.inf_centralizer_eq_map_center T
  rw [inf_eq_right.mpr (centralizer_le T hindex g houter)] at he
  exact he

end Feit.DoubleCoverOriginalCentralizerR36
