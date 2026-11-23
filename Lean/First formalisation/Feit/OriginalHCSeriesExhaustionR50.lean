import Feit.CharacterTypes
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-! Exhaust actual character functions from independently classified Jordan labels.
The source contains per-support HC labels/injectivity, distinct cuspidal supports,
and the mandatory inclusion of every constructed constituent in the original
rational series. Its Jordan equivalence is independent of the HC maps. In
particular, no surjectivity or desired union of HC supports is a source field.
Only the finite cardinal equality is supplied by the concrete label arithmetic.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OriginalHCSeriesExhaustionR50

structure Source (G : Type) [Group G] (I : Type) (Label : I → Type)
    (FullLabel : Type) where
  series : Set (Irr G)
  hc : I → Set (Irr G)
  character : (i : I) → Label i → Irr G
  in_support : ∀ i l, character i l ∈ hc i
  in_series : ∀ i l, character i l ∈ series
  distinct : ∀ i, Function.Injective (character i)
  separate : Pairwise (fun i j => Disjoint (hc i) (hc j))
  jordan : series ≃ FullLabel

namespace Source
variable {G : Type} [Group G] {I : Type} {Label : I → Type} {FullLabel : Type}
  (P : Source G I Label FullLabel)

/-- Every value is the original induced character, with its required inclusion. -/
def actualMap (x : Σ i, Label i) : P.series :=
  ⟨P.character x.1 x.2, P.in_series x.1 x.2⟩

theorem actualMap_injective : Function.Injective P.actualMap := by
  classical
  rintro ⟨i,l⟩ ⟨j,m⟩ he
  have hv : P.character i l = P.character j m := congrArg Subtype.val he
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (P.separate hn) (P.in_support i l)
      (hv.symm ▸ P.in_support j m)
  subst j
  have hl : l = m := P.distinct i hv
  subst m
  rfl

variable [Fintype I] [∀ i, Fintype (Label i)] [Fintype FullLabel]
  (hcard : Fintype.card (Σ i, Label i) = Fintype.card FullLabel)

include hcard in
/-- Finite exhaustion uses an independent Jordan count, not HC surjectivity. -/
theorem actualMap_bijective : Function.Bijective P.actualMap := by
  classical
  letI : Fintype P.series := Fintype.ofEquiv FullLabel P.jordan.symm
  apply (Fintype.bijective_iff_injective_and_card P.actualMap).mpr
  exact ⟨P.actualMap_injective, hcard.trans (Fintype.card_congr P.jordan).symm⟩

def actualEquiv : (Σ i, Label i) ≃ P.series :=
  Equiv.ofBijective P.actualMap (P.actualMap_bijective hcard)

def selectedLabel (chi : P.series) : Σ i, Label i :=
  (P.actualEquiv hcard).symm chi

theorem selected_character (chi : P.series) :
    P.character (P.selectedLabel hcard chi).1 (P.selectedLabel hcard chi).2 = chi.val := by
  exact congrArg Subtype.val ((P.actualEquiv hcard).apply_symm_apply chi)

theorem selected_trace (chi : P.series) :
    (P.character (P.selectedLabel hcard chi).1 (P.selectedLabel hcard chi).2 : G → ℂ) =
      (chi.val : G → ℂ) :=
  congrArg (fun c : Irr G => (c : G → ℂ)) (P.selected_character hcard chi)

theorem selected_support (chi : P.series) :
    chi.val ∈ P.hc (P.selectedLabel hcard chi).1 := by
  rw [← P.selected_character hcard chi]
  exact P.in_support _ _

include hcard in
theorem original_exhaustion (chi : Irr G) (hchi : chi ∈ P.series) :
    ∃ i l, P.character i l = chi := by
  let x := P.selectedLabel hcard ⟨chi,hchi⟩
  exact ⟨x.1,x.2,P.selected_character hcard ⟨chi,hchi⟩⟩

include hcard in
/-- This equality concerns the actual enumerated HC images, not arbitrary sets. -/
theorem original_series_eq :
    P.series = {chi | ∃ i l, P.character i l = chi} := by
  ext chi
  constructor
  · exact P.original_exhaustion hcard chi
  · rintro ⟨i,l,rfl⟩
    exact P.in_series i l

include hcard in
theorem original_property (Q : Irr G → Prop)
    (hQ : ∀ i l, Q (P.character i l)) (chi : Irr G) (hchi : chi ∈ P.series) :
    Q chi := by
  obtain ⟨i,l,he⟩ := P.original_exhaustion hcard chi hchi
  exact he ▸ hQ i l

theorem original_card : Nat.card P.series = Fintype.card FullLabel := by
  rw [Nat.card_congr P.jordan, Nat.card_eq_fintype_card]

end Source

#check Source
#check Source.actualMap
#check Source.actualMap_injective
#check Source.actualMap_bijective
#check Source.actualEquiv
#check Source.selectedLabel
#check Source.selected_character
#check Source.selected_trace
#check Source.selected_support
#check Source.original_exhaustion
#check Source.original_series_eq
#check Source.original_property
#check Source.original_card
end Feit.OriginalHCSeriesExhaustionR50
