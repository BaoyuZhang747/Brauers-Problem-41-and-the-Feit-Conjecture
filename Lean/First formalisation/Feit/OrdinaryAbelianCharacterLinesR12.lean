import Feit.OrdinaryAbelianQuotientTwistSumR12

/-! Irreducible characters of a finite abelian group are identified with the
actual unit-valued linear characters by their trace functions. The quotient
sum is then indexed by the manuscript's literal Irr family. -/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.OrdinaryAbelianCharacterLinesR12

variable (Q : Type*) [Group Q] [Finite Q] [IsMulCommutative Q]

def line (tau : Irr Q) : Q →* ℂˣ := tau.realization.determinantCharacter

theorem line_apply (tau : Irr Q) (q : Q) : (line Q tau q : ℂ) = tau q := by
  have hd := tau.realization.degree_eq_one_of_isMulCommutative
  simpa only [line, Irr.realization_character] using
    (tau.realization.character_eq_determinant_of_degree_one hd q).symm

def characterEquiv : Irr Q ≃ (Q →* ℂˣ) where
  toFun := line Q
  invFun ell := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter ell)
  left_inv tau := by
    apply Irr.ext
    intro q
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter (line Q tau)).character q = tau q
    rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character, line_apply]
  right_inv ell := by
    apply MonoidHom.ext
    intro q
    apply Units.ext
    rw [line_apply]
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character ell q

theorem characterEquiv_apply (tau : Irr Q) (q : Q) :
    (characterEquiv Q tau q : ℂ) = tau q := line_apply Q tau q

theorem characterEquiv_symm_apply (ell : Q →* ℂˣ) (q : Q) :
    (characterEquiv Q).symm ell q = (ell q : ℂ) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter_character ell q

theorem sum_irreducible_characters [Fintype (Irr Q)] [Fintype (Q →* ℂˣ)] (q : Q) :
    (∑ tau : Irr Q, tau q) = if q = 1 then (Nat.card Q : ℂ) else 0 := by
  calc
    _ = ∑ tau : Irr Q, (characterEquiv Q tau q : ℂ) := by
      apply Finset.sum_congr rfl
      intro tau _
      exact (characterEquiv_apply Q tau q).symm
    _ = ∑ ell : Q →* ℂˣ, (ell q : ℂ) :=
      Equiv.sum_comp (characterEquiv Q) (fun ell => (ell q : ℂ))
    _ = _ := OrdinaryAbelianQuotientTwistSumR12.sum_lines q

variable {G : Type} [Group G] [Fintype G]
  (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
  [Fintype (Irr (G ⧸ N))] [Fintype (G ⧸ N →* ℂˣ)]

theorem sum_quotient_irr_twist_pairing (f h : G → ℂ) :
    (∑ tau : Irr (G ⧸ N), characterInnerProduct
      (fun g => tau (QuotientGroup.mk' N g) * f g) h) =
      characterInnerProduct (f ∘ N.subtype) (h ∘ N.subtype) := by
  calc
    _ = ∑ tau : Irr (G ⧸ N), characterInnerProduct
        (fun g => (characterEquiv (G ⧸ N) tau (QuotientGroup.mk' N g) : ℂ) * f g) h := by
      apply Finset.sum_congr rfl
      intro tau _
      congr 1
      funext g
      rw [characterEquiv_apply]
    _ = ∑ ell : G ⧸ N →* ℂˣ, characterInnerProduct
        (fun g => (ell (QuotientGroup.mk' N g) : ℂ) * f g) h :=
      Equiv.sum_comp (characterEquiv (G ⧸ N)) (fun ell => characterInnerProduct
        (fun g => (ell (QuotientGroup.mk' N g) : ℂ) * f g) h)
    _ = _ := OrdinaryAbelianQuotientTwistSumR12.sum_quotient_twist_pairing N f h

end Feit.OrdinaryAbelianCharacterLinesR12
