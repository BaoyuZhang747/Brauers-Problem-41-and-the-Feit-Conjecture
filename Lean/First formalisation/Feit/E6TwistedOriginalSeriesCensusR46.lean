import Feit.E6TwistedPrincipalLabelsR46
import Feit.E6TwistedTwoHeckeDegreesR46
import Feit.E6TwistedTwoCommonReturnR45

/-! Original twisted E6 involution series: twenty actual principal
characters indexed by the non-staircase partitions, plus the two actual
cuspidal-induced characters. The native partition census, unequal degrees
and Harish-Chandra separation derive an exhaustive bijection of actual
trace characters. Distinct matrix realization records would not suffice.
The Jordan cardinality22, actual principal dictionary/injectivity and
Harish-Chandra membership/separation remain precise cited inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedOriginalSeriesCensusR46
open E6OriginalSeriesExhaustionR44 E6InvolutionPartitionExponentsR43
open E6TwistedTwoCommonReturnR45

variable {G : Type} [Group G] [Finite G]
  (series : Finset (Irr G)) (principal : PrincipalLabel → Irr G)
  (chi psi : Irr G)
  (hin : ∀ l, principal l ∈ series)
  (hchi : chi ∈ series) (hpsi : psi ∈ series)

def actualMap (l : PrincipalLabel ⊕ Bool) : {c // c ∈ series} :=
  match l with
  | .inl i => ⟨principal i, hin i⟩
  | .inr false => ⟨chi, hchi⟩
  | .inr true => ⟨psi, hpsi⟩

theorem actualMap_injective
    (hdistinct : Function.Injective principal) (hdegree : chi.degree ≠ psi.degree)
    (principalSeries : Set (Irr G)) (hprincipal : ∀ l, principal l ∈ principalSeries)
    (hchiOut : chi ∉ principalSeries) (hpsiOut : psi ∉ principalSeries) :
    Function.Injective (actualMap series principal chi psi hin hchi hpsi) := by
  have hne : chi ≠ psi := fun h => hdegree (congrArg Irr.degree h)
  intro a b hab
  have h := congrArg Subtype.val hab
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (hdistinct h)
    | inr b =>
      cases b
      · change principal i = chi at h
        exact False.elim (hchiOut (h ▸ hprincipal i))
      · change principal i = psi at h
        exact False.elim (hpsiOut (h ▸ hprincipal i))
  | inr a =>
    cases b with
    | inl j =>
      cases a
      · change chi = principal j at h
        exact False.elim (hchiOut (h.symm ▸ hprincipal j))
      · change psi = principal j at h
        exact False.elim (hpsiOut (h.symm ▸ hprincipal j))
    | inr b =>
      cases a <;> cases b
      · rfl
      · exact False.elim (hne h)
      · exact False.elim (hne h.symm)
      · rfl

theorem original_twenty_two_bijective
    (hdistinct : Function.Injective principal)
    (principalSeries : Set (Irr G)) (hprincipal : ∀ l, principal l ∈ principalSeries)
    (hchiOut : chi ∉ principalSeries) (hpsiOut : psi ∉ principalSeries)
    (q r : ℕ) (hq : 1 < q) (hr : 0 < r)
    (hGM : psi.degree = q ^ r * chi.degree ∨ chi.degree = q ^ r * psi.degree)
    (hseries : series.card = 22) :
    Function.Bijective (actualMap series principal chi psi hin hchi hpsi) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨actualMap_injective series principal chi psi hin hchi hpsi hdistinct
    (E6TwistedTwoHeckeDegreesR46.degree_ne chi psi q r hq hr hGM)
    principalSeries hprincipal hchiOut hpsiOut, ?_⟩
  simp only [Fintype.card_sum, principal_label_card, Fintype.card_bool,
    Fintype.card_coe, hseries]

include hin hchi hpsi in
theorem original_twenty_two_exhaustion
    (hdistinct : Function.Injective principal)
    (principalSeries : Set (Irr G)) (hprincipal : ∀ l, principal l ∈ principalSeries)
    (hchiOut : chi ∉ principalSeries) (hpsiOut : psi ∉ principalSeries)
    (q r : ℕ) (hq : 1 < q) (hr : 0 < r)
    (hGM : psi.degree = q ^ r * chi.degree ∨ chi.degree = q ^ r * psi.degree)
    (hseries : series.card = 22) (rho : Irr G) (hrho : rho ∈ series) :
    (∃ l, rho = principal l) ∨ rho = chi ∨ rho = psi := by
  obtain ⟨l, hl⟩ := (original_twenty_two_bijective series principal chi psi hin hchi hpsi
    hdistinct principalSeries hprincipal hchiOut hpsiOut q r hq hr hGM hseries).2
      ⟨rho, hrho⟩
  have h := (congrArg Subtype.val hl).symm
  cases l with
  | inl i => exact Or.inl ⟨i, h⟩
  | inr b =>
    cases b
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end Feit.E6TwistedOriginalSeriesCensusR46
