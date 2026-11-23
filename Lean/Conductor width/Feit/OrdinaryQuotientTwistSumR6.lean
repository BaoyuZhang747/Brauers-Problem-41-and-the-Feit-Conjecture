import Feit.FiniteCharacterOrbitSeparationR3
import Feit.CyclicRestrictionCountsR4

/-! Actual quotient-line orthogonality and the restriction pairing sum.
This is finite character algebra for a cyclic normal quotient, without a
Harish--Chandra branching input or a supplied reciprocity identity. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryQuotientTwistSumR6

variable {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q]
  [Fintype (Q →* ℂˣ)]

theorem sum_lines (q : Q) :
    (∑ ell : Q →* ℂˣ, (ell q : ℂ)) =
      if q = 1 then (Nat.card Q : ℂ) else 0 := by
  classical
  let ev : (Q →* ℂˣ) →* ℂˣ :=
    { toFun := fun ell => ell q, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have he : ev = 1 ↔ q = 1 := by
    constructor
    · intro h
      obtain ⟨ell, hell⟩ := exists_faithful_linearCharacter (G := Q)
      apply hell
      exact (congrArg (fun f : (Q →* ℂˣ) →* ℂˣ => f ell) h).trans ell.map_one.symm
    · rintro rfl
      exact MonoidHom.ext fun ell => ell.map_one
  have h := FiniteCharacterOrbitSeparationR3.character_sum ev
  change (∑ ell : Q →* ℂˣ, (ell q : ℂ)) =
    if ev = 1 then (Fintype.card (Q →* ℂˣ) : ℂ) else 0 at h
  rw [he, ← Nat.card_eq_fintype_card, ExtensionReturnHom.lineGroup_card] at h
  exact h

variable {G : Type} [Group G] [Fintype G]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  [Fintype (G ⧸ N →* ℂˣ)]

theorem sum_quotient_twist_pairing (f h : G → ℂ) :
    (∑ ell : G ⧸ N →* ℂˣ, characterInnerProduct
      (fun g => (ell (QuotientGroup.mk' N g) : ℂ) * f g) h) =
      characterInnerProduct (f ∘ N.subtype) (h ∘ N.subtype) := by
  classical
  let : Fintype N := Fintype.ofFinite N
  have hinner : (∑ ell : G ⧸ N →* ℂˣ, ∑ g : G,
      h g * ((ell (QuotientGroup.mk' N g⁻¹) : ℂ) * f g⁻¹)) =
      (Nat.card (G ⧸ N) : ℂ) * ∑ n : N, h n * f (n : G)⁻¹ := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ g : G, (h g * f g⁻¹) *
          ∑ ell : G ⧸ N →* ℂˣ, (ell (QuotientGroup.mk' N g⁻¹) : ℂ) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ell _
        ring
      _ = ∑ g : G, if g ∈ N then (Nat.card (G ⧸ N) : ℂ) * (h g * f g⁻¹) else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        rw [sum_lines]
        have he : QuotientGroup.mk' N g⁻¹ = 1 ↔ g ∈ N := by
          exact (QuotientGroup.eq_one_iff g⁻¹).trans N.inv_mem_iff
        rw [he]
        split_ifs <;> ring
      _ = ∑ n : N, (Nat.card (G ⧸ N) : ℂ) * (h n * f (n : G)⁻¹) := by
        have hs := Finset.sum_subtype (p := fun g : G => g ∈ N)
          (F := (inferInstance : Fintype N))
          (Finset.univ.filter (fun g : G => g ∈ N))
          (fun g => by simp) (fun g => (Nat.card (G ⧸ N) : ℂ) * (h g * f g⁻¹))
        simpa only [Finset.sum_filter] using hs
      _ = _ := (Finset.mul_sum _ _ _).symm
  unfold characterInnerProduct
  rw [Subsingleton.elim (Fintype.ofFinite G) (inferInstance : Fintype G),
    Subsingleton.elim (Fintype.ofFinite N) (inferInstance : Fintype N)]
  change (∑ ell : G ⧸ N →* ℂˣ, (Nat.card G : ℂ)⁻¹ *
    ∑ g : G, h g * ((ell (QuotientGroup.mk' N g⁻¹) : ℂ) * f g⁻¹)) =
    (Nat.card N : ℂ)⁻¹ * ∑ n : N, h n * f (n : G)⁻¹
  rw [← Finset.mul_sum, hinner, ← N.card_mul_index, Nat.cast_mul]
  change ((Nat.card N : ℂ) * (Nat.card (G ⧸ N) : ℂ))⁻¹ *
    ((Nat.card (G ⧸ N) : ℂ) * _) = _
  have hn : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq : (Nat.card (G ⧸ N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

/-- All literal determinant-twist zero/one coefficients count the actual
restriction packet. No selected constituent or matrix is supplied. -/
theorem restricted_pairing_eq_packet_card (rho : Irr G) (h : G → ℂ)
    (htwist : ∀ ell : G ⧸ N →* ℂˣ,
      characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ) h =
        if rho.twist (ell.comp (QuotientGroup.mk' N)) = rho then 1 else 0) :
    characterInnerProduct ((rho : G → ℂ) ∘ N.subtype) (h ∘ N.subtype) =
      (Nat.card {chi : Irr N // Irr.LiesAbove N.subtype chi rho} : ℂ) := by
  classical
  rw [← sum_quotient_twist_pairing N (rho : G → ℂ) h]
  have hv (ell : G ⧸ N →* ℂˣ) :
      (fun g => (ell (QuotientGroup.mk' N g) : ℂ) * rho g) =
        (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ) := by
    funext g
    simp only [Irr.twist_apply, MonoidHom.comp_apply, mul_comm]
  simp_rw [hv, htwist]
  rw [CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast
  simp

end Feit.OrdinaryQuotientTwistSumR6
