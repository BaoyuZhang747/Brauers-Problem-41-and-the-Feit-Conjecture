import Feit.OrdinarySelectedPacketR6
import Feit.B3LinearOriginalInducedResponseR48

/-! The exact Jordan multiplicities for the split GL3 centralizer identify
which original D characters occur before restriction to S. The published
GM4.7.1(1)/type-A input is the literal pairing dictionary 1,2,1, with zero
outside this three-character Jordan family. Integral character expansion
and nonnegative restriction multiplicities then give the actual support
on S. No six-character restriction, selected sign matching or field outcome
is assumed. The literal restriction-of-induction equivalence is separate
from this cited Jordan input and must bind to the same original beta. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalJordanSupportR48
open Representation
open scoped BigOperators Classical

variable {D S V : Type} [Group D] [Finite D] [Group S] [Fintype S]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ D V) (inc : S →* D) (J : Fin 3 → Irr D)

def multiplicity : Fin 3 → ℕ := ![1,2,1]

theorem multiplicity_pos (i : Fin 3) : 0 < multiplicity i := by
  fin_cases i <;> decide

variable (hGM : ∀ chi : Irr D, characterInnerProduct (chi : D → ℂ) R.character =
  ∑ i : Fin 3, if J i = chi then (multiplicity i : ℂ) else 0)

include hGM in
theorem original_ambient_expansion :
    R.character = fun d => ∑ i : Fin 3, (multiplicity i : ℂ) * J i d := by
  have hv : OrdinaryVirtualExpansionR2.character R =
      ∑ i : Fin 3, Finsupp.single (J i) (multiplicity i : ℤ) := by
    ext chi
    apply Int.cast_injective (α := ℂ)
    rw [OrdinaryVirtualExpansionR2.coefficient_pairing,hGM]
    simp only [Finsupp.finset_sum_apply,Int.cast_sum,Finsupp.single_apply,
      Int.cast_ite,Int.cast_natCast,Int.cast_zero]
  rw [← OrdinaryVirtualExpansionR2.character_values R,hv]
  change VirtualCharacter.characterAddHom _ = _
  rw [map_sum]
  funext d
  simp only [Finset.sum_apply,VirtualCharacter.characterAddHom,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,VirtualCharacter.character_single,Int.cast_natCast]

include hGM in
theorem original_restriction_support (chi : Irr S) :
    characterInnerProduct (chi : S → ℂ) (Representation.character (R.comp inc)) ≠ 0 ↔
      ∃ i : Fin 3, Irr.LiesAbove inc chi (J i) := by
  have hsum : characterInnerProduct (chi : S → ℂ) (Representation.character (R.comp inc)) =
      ∑ i : Fin 3, (multiplicity i : ℂ) *
        characterInnerProduct (chi : S → ℂ) ((J i : D → ℂ) ∘ inc) := by
    change characterInnerProduct (chi : S → ℂ) (R.character ∘ inc) = _
    rw [original_ambient_expansion R J hGM]
    unfold characterInnerProduct
    simp_rw [Function.comp_apply,Finset.sum_mul]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  let mu (i : Fin 3) := Module.finrank ℂ
    (IntertwiningMap chi.realization.representation ((J i).realization.representation.comp inc))
  have hp : characterInnerProduct (chi : S → ℂ) (Representation.character (R.comp inc)) =
      ((∑ i : Fin 3, multiplicity i * mu i : ℕ) : ℂ) := by
    rw [hsum]
    simp only [Irr.pairing_eq_finrank,Nat.cast_sum,Nat.cast_mul,mu]
  constructor
  · intro hn
    by_contra hex
    push_neg at hex
    apply hn
    rw [hp]
    have hzero (i : Fin 3) : mu i = 0 := by
      have hi : characterInnerProduct (chi : S → ℂ) ((J i : D → ℂ) ∘ inc) = 0 :=
        not_not.mp (hex i)
      rw [Irr.pairing_eq_finrank] at hi
      exact_mod_cast hi
    simp [hzero]
  · rintro ⟨i,hi⟩ hz
    have hzNat : ∑ j : Fin 3, multiplicity j * mu j = 0 := by
      exact_mod_cast (hp.symm.trans hz)
    have hterm : multiplicity i * mu i = 0 :=
      (Finset.sum_eq_zero_iff.mp hzNat) i (Finset.mem_univ i)
    have hmu : mu i = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (Nat.ne_of_gt (multiplicity_pos i))
    apply hi
    rw [Irr.pairing_eq_finrank]
    change (mu i : ℂ) = 0
    rw [hmu,Nat.cast_zero]

variable (B : Subgroup S) (beta : B →* ℂˣ)
  (E : Representation.Equiv (R.comp inc) (B3LinearOriginalInducedResponseR48.original B beta))

include hGM E in
theorem original_induced_constituent (chi : Irr S)
    (f : IntertwiningMap chi.realization.representation
      (B3LinearOriginalInducedResponseR48.original B beta)) (hf : f ≠ 0) :
    ∃ i : Fin 3, Irr.LiesAbove inc chi (J i) := by
  have hocc := (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    chi.realization.representation (B3LinearOriginalInducedResponseR48.original B beta)).mpr ⟨f,hf⟩
  change characterInnerProduct chi.realization.character
    (B3LinearOriginalInducedResponseR48.original B beta).character ≠ 0 at hocc
  rw [Irr.realization_character,← Representation.char_iso E] at hocc
  exact (original_restriction_support R inc J hGM chi).mp hocc

end Feit.B3LinearOriginalJordanSupportR48
