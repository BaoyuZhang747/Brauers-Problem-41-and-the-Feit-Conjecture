import Feit.OrdinaryQuotientTwistSumR6
import Feit.CyclicCharacterRestriction

/-! Quotient-line orthogonality and the literal restriction-pairing sum for
any finite abelian quotient. Point separation and the dual cardinality are
derived from finite-abelian duality over C; no orthogonality premise is used. -/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.OrdinaryAbelianQuotientTwistSumR12

variable {Q : Type*} [Group Q] [Finite Q] [IsMulCommutative Q]
  [Fintype (Q →* ℂˣ)]

theorem sum_lines (q : Q) :
    (∑ ell : Q →* ℂˣ, (ell q : ℂ)) =
      if q = 1 then (Nat.card Q : ℂ) else 0 := by
  classical
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  let ev : (Q →* ℂˣ) →* ℂˣ :=
    { toFun := fun ell => ell q, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have he : ev = 1 ↔ q = 1 := by
    constructor
    · intro h
      by_contra hq
      obtain ⟨ell, hell⟩ :=
        CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℂ hq
      exact hell (congrArg (fun f : (Q →* ℂˣ) →* ℂˣ => f ell) h)
    · rintro rfl
      exact MonoidHom.ext fun ell => ell.map_one
  have h := FiniteCharacterOrbitSeparationR3.character_sum ev
  change (∑ ell : Q →* ℂˣ, (ell q : ℂ)) =
    if ev = 1 then (Fintype.card (Q →* ℂˣ) : ℂ) else 0 at h
  rw [he, ← Nat.card_eq_fintype_card,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ] at h
  exact h

variable {G : Type} [Group G] [Fintype G]
  (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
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

end Feit.OrdinaryAbelianQuotientTwistSumR12
