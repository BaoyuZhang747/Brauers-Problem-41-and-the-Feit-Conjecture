import Feit.E6InvolutionOriginalRestrictionR44

/-! ANTI6 of the current exceptional twisted-E6 series.
The same rational-series partition and quotient-twist source clauses apply
to the actual parameter of order two OR four. The involution case reuses
the old native order argument; the quartic case derives order twelve.
The actual restricted representation and cross pairing are constructed from
the retained general R12 quotient-line sum. No irreducible restriction,
diagonal invariance, class label or selected parent is a raw input.
Actual rational-series occurrence (ANTI5) and the Hecke extensions remain
separate upstream/downstream constructor obligations.
-/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.E6TwistedAntiOriginalRestrictionR54

variable {D H : Type} [Group D] [Finite D] [Group H]

theorem not_isConj (s z : H) (hs : orderOf s = 2 ∨ orderOf s = 4)
    (hz : orderOf z = 3) (hcentral : z ∈ Subgroup.center H) :
    ¬ IsConj s (s * z) := by
  rcases hs with hs | hs
  · exact E6InvolutionOriginalRestrictionR44.not_isConj s z hs hz hcentral
  · have hc : Commute s z := Subgroup.mem_center_iff.mp hcentral s
    have hsz : orderOf (s * z) = 12 := by
      rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hs, hz]; decide), hs, hz]
    intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    have he : orderOf (s * z) = orderOf s := by
      rw [← hg]
      exact (MulAut.conj g).orderOf_eq s
    rw [hsz, hs] at he
    contradiction

variable (S : Subgroup D) [S.Normal] [IsMulCommutative (D ⧸ S)]
  (s : H) (hs : orderOf s = 2 ∨ orderOf s = 4) (series : H → Set (Irr D))
  (hpartition : ∀ t u, ¬ IsConj t u → Disjoint (series t) (series u))
  (z : (D ⧸ S →* ℂˣ) → H)
  (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
  (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center H)
  (htwist : ∀ ell, ell ≠ 1 → ∀ chi ∈ series s,
    chi.twist (ell.comp (QuotientGroup.mk' S)) ∈ series (s * z ell))

include hs hpartition hz hcentral htwist in
theorem nontrivial_twist_ne (ell : D ⧸ S →* ℂˣ) (hne : ell ≠ 1)
    {chi psi : Irr D} (hc : chi ∈ series s) (hp : psi ∈ series s) :
    chi.twist (ell.comp (QuotientGroup.mk' S)) ≠ psi := by
  intro he
  have hdis := hpartition s (s * z ell)
    (not_isConj s (z ell) hs (hz ell hne) (hcentral ell hne))
  have ht := htwist ell hne chi hc
  rw [he] at ht
  exact Set.disjoint_left.mp hdis hp ht

include hs hpartition hz hcentral htwist in
/-- The manuscript's literal Frobenius-reciprocity equation. -/
theorem restriction_pairing {chi psi : Irr D}
    (hc : chi ∈ series s) (hp : psi ∈ series s) :
    characterInnerProduct ((chi : D → ℂ) ∘ S.subtype)
      ((psi : D → ℂ) ∘ S.subtype) = if psi = chi then 1 else 0 := by
  classical
  letI : Fintype D := Fintype.ofFinite D
  letI : Fintype (D ⧸ S →* ℂˣ) := Fintype.ofFinite _
  rw [← OrdinaryAbelianQuotientTwistSumR12.sum_quotient_twist_pairing S]
  have hv (ell : D ⧸ S →* ℂˣ) :
      (fun g => (ell (QuotientGroup.mk' S g) : ℂ) * chi g) =
        (chi.twist (ell.comp (QuotientGroup.mk' S)) : D → ℂ) := by
    funext g
    simp only [Irr.twist_apply, MonoidHom.comp_apply, mul_comm]
  simp_rw [hv, OrdinaryFiniteCharacterExpansionR6.irreducible_pairing]
  rw [Finset.sum_eq_single (1 : D ⧸ S →* ℂˣ)]
  · simp
  · intro ell _ hne
    have hn := nontrivial_twist_ne S s hs series hpartition z hz hcentral htwist ell hne hc hp
    simp [Ne.symm hn]
  · simp

include hs hpartition hz hcentral htwist in
/-- Irreducibility of the restriction of the SAME ordinary realization. -/
theorem restriction_irreducible {chi : Irr D} (hc : chi ∈ series s) :
    Representation.IsIrreducible (chi.realization.representation.comp S.subtype) := by
  classical
  letI : Nonempty (Fin chi.realization.dimension) := ⟨⟨0, chi.realization.degree_pos⟩⟩
  let R : Representation ℂ S (Fin chi.realization.dimension → ℂ) :=
    chi.realization.representation.comp S.subtype
  have hR : R.character = (chi : D → ℂ) ∘ S.subtype := by
    change chi.realization.character ∘ S.subtype = _
    rw [Irr.realization_character]
  have hnorm : characterInnerProduct R.character R.character = 1 := by
    rw [hR, restriction_pairing S s hs series hpartition z hz hcentral htwist hc hc]
    simp
  have hdim : Module.finrank ℂ (Representation.IntertwiningMap R R) = 1 := by
    rw [characterInnerProduct_eq_finrank] at hnorm
    exact_mod_cast hnorm
  exact irreducible_of_finrank_intertwining_self_eq_one R hdim

/-- The SAME restricted matrices, with irreducibility derived above. -/
def restrictedCharacter (chi : Irr D) (hc : chi ∈ series s) :
    OrdinaryIrreducibleCharacter S :=
  ⟨chi.realization.dimension, chi.realization.representation.comp S.subtype,
    restriction_irreducible S s hs series hpartition z hz hcentral htwist hc⟩

theorem restrictedCharacter_trace (chi : Irr D) (hc : chi ∈ series s) :
    (restrictedCharacter S s hs series hpartition z hz hcentral htwist chi hc).character =
      (chi : D → ℂ) ∘ S.subtype := by
  change chi.realization.character ∘ S.subtype = _
  rw [Irr.realization_character]

include hs hpartition hz hcentral htwist in
theorem actual_restriction {chi : Irr D} (hc : chi ∈ series s) :
    ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = (chi : D → ℂ) ∘ S.subtype := by
  exact ⟨restrictedCharacter S s hs series hpartition z hz hcentral htwist chi hc,
    restrictedCharacter_trace S s hs series hpartition z hz hcentral htwist chi hc⟩

include hs hpartition hz hcentral htwist in
theorem restriction_injective {chi psi : Irr D}
    (hc : chi ∈ series s) (hp : psi ∈ series s)
    (he : (chi : D → ℂ) ∘ S.subtype = (psi : D → ℂ) ∘ S.subtype) : chi = psi := by
  classical
  have hcross := restriction_pairing S s hs series hpartition z hz hcentral htwist hc hp
  have hself := restriction_pairing S s hs series hpartition z hz hcentral htwist hp hp
  rw [he, hself] at hcross
  by_contra hn
  simp [Ne.symm hn] at hcross

end Feit.E6TwistedAntiOriginalRestrictionR54
