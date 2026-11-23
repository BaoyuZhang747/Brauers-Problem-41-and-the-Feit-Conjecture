import Feit.E6TwistedOriginalSeriesCensusR46

/-! The two literal subpackets of the original twisted E6 involution
series. Their counts are derived from the same checked twenty-two-character
bijection. No subpacket cardinality or coefficient-field conclusion is an
input. These are the predicates transported by sourceOf_subpacket_card. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedOriginalSubpacketCensusR48
open E6TwistedOriginalSeriesCensusR46 E6TwistedTwoCommonReturnR45

variable {G : Type} [Group G] [Finite G]
  (series : Finset (Irr G)) (principal : PrincipalLabel → Irr G)
  (chi psi : Irr G)
  (hin : ∀ l, principal l ∈ series)
  (hchi : chi ∈ series) (hpsi : psi ∈ series)
  (hdistinct : Function.Injective principal)
  (principalSeries : Set (Irr G)) (hprincipal : ∀ l, principal l ∈ principalSeries)
  (hchiOut : chi ∉ principalSeries) (hpsiOut : psi ∉ principalSeries)
  (q r : ℕ) (hq : 1 < q) (hr : 0 < r)
  (hGM : psi.degree = q ^ r * chi.degree ∨ chi.degree = q ^ r * psi.degree)
  (hseries : series.card = 22)

include hin hchi hpsi hdistinct hprincipal hchiOut hpsiOut hq hr hGM hseries in
/-- The twenty actual principal characters, as a subtype of this packet. -/
theorem original_principal_subpacket_card :
    Nat.card {c : {rho // rho ∈ series} // ∃ l, c.val = principal l} = 20 := by
  classical
  have hbij := original_twenty_two_bijective series principal chi psi hin hchi hpsi
    hdistinct principalSeries hprincipal hchiOut hpsiOut q r hq hr hGM hseries
  let f : PrincipalLabel → {c : {rho // rho ∈ series} // ∃ l, c.val = principal l} :=
    fun l => ⟨actualMap series principal chi psi hin hchi hpsi (.inl l), ⟨l, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Sum.inl.inj (hbij.1 (congrArg Subtype.val hab))
    · rintro ⟨c, l, hl⟩
      refine ⟨l, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hl.symm
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_eq_fintype_card, principal_label_card] at hc
  exact hc.symm

include hin hchi hpsi hdistinct hprincipal hchiOut hpsiOut hq hr hGM hseries in
/-- The two actual cuspidal-induced characters, in the very same packet. -/
theorem original_cuspidal_subpacket_card :
    Nat.card {c : {rho // rho ∈ series} // ∃ b, c.val = branch chi psi b} = 2 := by
  classical
  have hbij := original_twenty_two_bijective series principal chi psi hin hchi hpsi
    hdistinct principalSeries hprincipal hchiOut hpsiOut q r hq hr hGM hseries
  have hb (b : Bool) :
      (actualMap series principal chi psi hin hchi hpsi (.inr b)).val = branch chi psi b := by
    cases b <;> rfl
  let f : Bool → {c : {rho // rho ∈ series} // ∃ b, c.val = branch chi psi b} :=
    fun b => ⟨actualMap series principal chi psi hin hchi hpsi (.inr b), ⟨b, hb b⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Sum.inr.inj (hbij.1 (congrArg Subtype.val hab))
    · rintro ⟨c, b, hb'⟩
      refine ⟨b, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact (hb b).trans hb'.symm
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hc
  exact hc.symm

end Feit.E6TwistedOriginalSubpacketCensusR48
