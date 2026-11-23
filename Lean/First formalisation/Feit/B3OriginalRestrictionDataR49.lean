import Feit.B3OriginalRegularRestrictionR49

/-! The actual integral restriction required by the retained faithful B3
consumer, on the same prescribed Spin character. Its two distinct terms
were derived from the original component source, so coefficient at most one
is now proved rather than supplied as a separate regular-restriction input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalRestrictionDataR49
open E7D4OriginalSeriesCensusR45 B3OriginalRegularRestrictionR49

theorem original_restriction_data {I : Type} (P : ComponentSource I id) (i : I)
    {N : Type} [Group N] (spin : N ≃* P.M)
    (rho : OrdinaryIrreducibleCharacter N) (delta : MulAut N)
    (hocc : Irr.LiesAbove P.M.subtype
      (Irr.ofOrdinary (rho.pullbackOfEquiv spin.symm)) (P.character P.s i))
    (hform : ∀ g : P.H, ∃ m : P.M,
      MulAut.conjNormal g = MulAut.conj m ∨
      MulAut.conjNormal g = MulAut.conj m * (spin.symm.trans (delta.trans spin)).symm) :
    (∀ n : P.M, P.character P.s i (n : P.H) =
      rho.character (spin.symm n) + rho.character (delta (spin.symm n))) ∧
    ∃ R : VirtualCharacter N,
      (∀ n : N, R.character n = P.character P.s i (spin n : P.H)) ∧
      (∀ chi : Irr N, R chi ≤ 1) := by
  classical
  have hpair := original_regular_pair P i (Irr.ofOrdinary (rho.pullbackOfEquiv spin.symm))
    hocc (spin.symm.trans (delta.trans spin)) hform
  have hrestriction := original_spin_restriction P i spin rho delta hocc hform
  let chi := Irr.ofOrdinary rho
  let psi := Irr.automorphism delta.symm chi
  have hne : chi ≠ psi := by
    intro he
    apply hpair.1
    apply Irr.ext
    intro n
    have hv := congrArg (fun c : Irr N => c (spin.symm n)) he
    change rho.character (spin.symm n) = psi (spin.symm n) at hv
    rw [show psi=Irr.automorphism delta.symm (Irr.ofOrdinary rho) from rfl,
      Irr.automorphism_apply] at hv
    rw [Irr.automorphism_apply]
    change rho.character (spin.symm n) =
      rho.character (spin.symm (spin (delta (spin.symm n))))
    simpa only [MulEquiv.symm_symm,MulEquiv.symm_apply_apply,Irr.coe_ofOrdinary] using hv
  let R : VirtualCharacter N := Finsupp.single chi 1 + Finsupp.single psi 1
  refine ⟨hrestriction,R,?_,?_⟩
  · intro n
    change VirtualCharacter.character (Finsupp.single chi 1 + Finsupp.single psi 1 : VirtualCharacter N) n = _
    rw [VirtualCharacter.character_add]
    simp only [Pi.add_apply,VirtualCharacter.character_single,Int.cast_one,one_mul]
    have h := hrestriction (spin n)
    simp only [MulEquiv.symm_apply_apply] at h
    change rho.character n + Irr.automorphism delta.symm (Irr.ofOrdinary rho) n = _
    simpa only [Irr.automorphism_apply,MulEquiv.symm_symm,Irr.coe_ofOrdinary] using h.symm
  · intro tau
    by_cases hc : tau=chi
    · subst tau
      simp [R,hne,hne.symm]
    · by_cases hp : tau=psi
      · subst tau
        simp [R,hne,hne.symm]
      · simp [R,hc,hp]

set_option pp.maxSteps 20000 in
#check original_restriction_data
end Feit.B3OriginalRestrictionDataR49
