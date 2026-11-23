import Feit.B3LinearOriginalDiagonalR46
import Feit.B3PairedStabilizerR44

/-! Actual B3 sign-character field fixation and diagonal exchange.
The field permutation and diagonal normalizer act on the SAME original
carrier. Their raw operator relations produce character identities by
the already-constructed literal range equivalences. Combined with native
sign-character distinctness, the diagonal action cannot fix either sign.
No fixed-character, swapped-character or stabilizer outcome is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalCharacterActionsR47
open Representation B3LinearOriginalDiagonalR46 B3LinearOriginalProjectorR46
open B3LinearCrossedOperatorsR46 B3LinearSignProjectorsR46

section Field
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (rho : Representation ℂ G V)
  (e : IntertwiningMap rho rho) (Phi : (Module.End ℂ V)ˣ) (phi : MulAut G)
  (hcomm : Commute Phi.val e.toLinearMap)
  (hcov : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))

include hcomm hcov in
theorem literal_range_field_fixed (g : G) :
    e.range.toRepresentation.character (phi g) = e.range.toRepresentation.character g := by
  have hproj : Phi.val * e.toLinearMap * Phi.inv = e.toLinearMap := by
    rw [hcomm.eq,mul_assoc,Phi.val_inv,mul_one]
  have he := original_range_diagonal_equiv rho e e Phi hproj phi hcov
  exact (congrFun (Representation.char_iso he) g).symm

end Field

section Diagonal
variable {A G V n : Type*} [Ring A] [Algebra ℂ A] [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fintype n] [DecidableEq n]
  (rho : Representation ℂ G V) (alpha : A ≃ₐ[ℂ] IntertwiningMap rho rho)
  (delta : A ≃ₐ[ℂ] A) (deltaG : MulAut G) (D : (Module.End ℂ V)ˣ)
  (hcov : ∀ g, D.val * rho g * D.inv = rho (deltaG g))
  (hconj : ∀ x : A, D.val * (alpha x).toLinearMap * D.inv = (alpha (delta x)).toLinearMap)
  (a b j : Aˣ) (ha : delta (a : A) = (a : A)) (hb : delta (b : A) = (b : A))
  (hj : delta (j : A) = -(j : A))
  (eta : Matrix n n ℂ →ₐ[ℂ] A)
  (hwords : ∀ M : Matrix n n ℂ, ∃ coeff : Fin 6 → ℂ,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)
  (i : n) (t : ℂ) (ht : t ≠ 0)

include hcov hconj ha hb hj hwords in
theorem original_diagonal_character_exchange (g : G) :
    (alpha (originalProjector eta i (-normalized (corrected a b j) t ht))).range.toRepresentation.character
      (deltaG g) =
    (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation.character g := by
  have he := original_sign_diagonal_equiv rho alpha delta deltaG D hcov hconj
    a b j ha hb hj eta hwords i t ht
  exact (congrFun (Representation.char_iso he) g).symm

variable [Finite G]
  (hc : normalized (corrected a b j) t ht * normalized (corrected a b j) t ht = 1)
  (hcomm : ∀ M, Commute (eta M) (normalized (corrected a b j) t ht))
  (hspan : ∀ x : A, ∃ M N : Matrix n n ℂ,
    x=eta M+eta N*normalized (corrected a b j) t ht)
  (hind : ∀ M N : Matrix n n ℂ,
    eta M+eta N*normalized (corrected a b j) t ht=0 → M=0 ∧ N=0)

include hcov hconj ha hb hj hwords hc hcomm hspan hind in
theorem original_negative_character_not_diagonal_fixed :
    ¬ ∀ g, (alpha (originalProjector eta i (-normalized (corrected a b j) t ht))).range.toRepresentation.character
      (deltaG g) =
      (alpha (originalProjector eta i (-normalized (corrected a b j) t ht))).range.toRepresentation.character g := by
  intro hfix
  apply B3LinearDistinctCharactersR46.original_sign_characters_distinct rho alpha eta i
    (normalized (corrected a b j) t ht) hc hcomm hspan hind
  funext g
  exact (hfix g).symm.trans (original_diagonal_character_exchange rho alpha delta deltaG D
    hcov hconj a b j ha hb hj eta hwords i t ht g)

include hcov hconj ha hb hj hwords hc hcomm hspan hind in
theorem original_positive_character_not_diagonal_fixed :
    ¬ ∀ g, (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation.character
      (deltaG g) =
      (alpha (originalProjector eta i (normalized (corrected a b j) t ht))).range.toRepresentation.character g := by
  intro hfix
  apply B3LinearDistinctCharactersR46.original_sign_characters_distinct rho alpha eta i
    (normalized (corrected a b j) t ht) hc hcomm hspan hind
  funext g
  have he := original_diagonal_character_exchange rho alpha delta deltaG D hcov hconj
    a b j ha hb hj eta hwords i t ht (deltaG.symm g)
  rw [deltaG.apply_symm_apply] at he
  have hf := hfix (deltaG.symm g)
  rw [deltaG.apply_symm_apply] at hf
  exact he.trans hf.symm

end Diagonal
end Feit.B3LinearOriginalCharacterActionsR47
