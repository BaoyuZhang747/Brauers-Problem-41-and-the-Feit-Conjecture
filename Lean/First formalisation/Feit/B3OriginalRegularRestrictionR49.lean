import Feit.E7D4OriginalSeriesCensusR45
import Feit.OrdinaryVirtualExpansionR2

/-! Exact two-term original regular restriction for a component-fixed label.
The same Jordan/component source gives two constituents. Actual Clifford
conjugacy and the original inner/diagonal normal form identify those two
characters; native cyclic multiplicity one then determines their literal
trace sum. No restriction, noninvariance or multiplicity outcome is input.
The same split-GL3 label, scalar twist and regular actor dictionaries remain
precise original source applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalRegularRestrictionR49
open E7D4OriginalSeriesCensusR45

private theorem inner_fixed {H : Type} [Group H] (rho : Irr H) (h : H) :
    Irr.automorphism (MulAut.conj h) rho = rho := by
  apply (Irr.automorphism_eq_self_iff (MulAut.conj h) rho).mpr
  intro n
  exact rho.apply_conj n h

/-- This consumer specializes the checked component-Jordan census at the
identity action on the original split-GL3 unipotent labels. -/
theorem original_regular_pair {I : Type} (P : ComponentSource I id) (i : I)
    (rho : Irr P.M) (hocc : Irr.LiesAbove P.M.subtype rho (P.character P.s i))
    (delta : MulAut P.M)
    (hform : ∀ g : P.H, ∃ m : P.M,
      MulAut.conjNormal g = MulAut.conj m ∨
      MulAut.conjNormal g = MulAut.conj m * delta.symm) :
    rho ≠ Irr.automorphism delta.symm rho ∧
      ∀ n : P.M, P.character P.s i (n : P.H) = rho n + rho (delta n) := by
  classical
  have hcard : Nat.card {tau : Irr P.M // Irr.LiesAbove P.M.subtype tau (P.character P.s i)}=2 := by
    have h := P.packet_card (fun _ => rfl) i
    simpa only [id_eq, ite_true, ComponentSource.Packet] using h
  have hs (tau : Irr P.M) (ht : Irr.LiesAbove P.M.subtype tau (P.character P.s i)) :
      tau=rho ∨ tau=Irr.automorphism delta.symm rho := by
    obtain ⟨g,hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate P.M
      (P.character P.s i) rho tau hocc ht
    obtain ⟨m,hm | hm⟩ := hform g
    · rw [hm,inner_fixed] at hg
      exact Or.inl hg.symm
    · rw [hm,Irr.automorphism_mul,inner_fixed] at hg
      exact Or.inr hg.symm
  have hex : ∃ tau : Irr P.M, Irr.LiesAbove P.M.subtype tau (P.character P.s i) ∧ tau ≠ rho := by
    by_contra hn
    have hu (tau : Irr P.M) (ht : Irr.LiesAbove P.M.subtype tau (P.character P.s i)) : tau=rho := by
      by_contra he
      exact hn ⟨tau,ht,he⟩
    have hsub : Subsingleton {tau : Irr P.M // Irr.LiesAbove P.M.subtype tau (P.character P.s i)} :=
      ⟨fun a b => Subtype.ext ((hu a.val a.property).trans (hu b.val b.property).symm)⟩
    have hone : Nat.card {tau : Irr P.M // Irr.LiesAbove P.M.subtype tau (P.character P.s i)}=1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsub,⟨⟨rho,hocc⟩⟩⟩
    omega
  obtain ⟨tau,ht,hne⟩ := hex
  have heq := (hs tau ht).resolve_left hne
  subst tau
  have hd : rho ≠ Irr.automorphism delta.symm rho := Ne.symm hne
  refine ⟨hd,?_⟩
  let R := (P.character P.s i).realization.representation.comp P.M.subtype
  have hR : Representation.character R=(P.character P.s i : P.H → ℂ) ∘ P.M.subtype := by
    change (P.character P.s i).realization.character ∘ P.M.subtype = _
    rw [Irr.realization_character]
  have hv : OrdinaryVirtualExpansionR2.character R =
      Finsupp.single rho 1 + Finsupp.single (Irr.automorphism delta.symm rho) 1 := by
    apply Finsupp.ext
    intro chi
    have he := OrdinaryVirtualExpansionR2.coefficient_pairing R chi
    rw [hR] at he
    by_cases hchi : chi=rho
    · subst chi
      rw [CyclicOrdinaryRestrictionR3.pairing_eq_one P.M (P.character P.s i) rho hocc] at he
      have hz : OrdinaryVirtualExpansionR2.character R rho=1 := by exact_mod_cast he
      simpa [hd,hd.symm] using hz
    · by_cases hj : chi=Irr.automorphism delta.symm rho
      · subst chi
        rw [CyclicOrdinaryRestrictionR3.pairing_eq_one P.M (P.character P.s i)
          (Irr.automorphism delta.symm rho) ht] at he
        have hz : OrdinaryVirtualExpansionR2.character R (Irr.automorphism delta.symm rho)=1 := by exact_mod_cast he
        simpa [hd,hd.symm] using hz
      · have hn : ¬ Irr.LiesAbove P.M.subtype chi (P.character P.s i) := by
          intro hh
          exact (hs chi hh).elim hchi hj
        rw [not_ne_iff.mp hn] at he
        have hz : OrdinaryVirtualExpansionR2.character R chi=0 := by exact_mod_cast he
        simpa [hchi,hj] using hz
  intro n
  have he := congrFun (OrdinaryVirtualExpansionR2.character_values R) n
  rw [hv,hR] at he
  simpa only [VirtualCharacter.character_add, Pi.add_apply,
    VirtualCharacter.character_single,Int.cast_one,one_mul,Function.comp_apply,
    Subgroup.subtype_apply,Irr.automorphism_apply,MulEquiv.symm_symm] using he.symm

/-- The same restriction is expressed on the prescribed original Spin
character, rather than an unrelated realization or a new chosen trace. -/
theorem original_spin_restriction {I : Type} (P : ComponentSource I id) (i : I)
    {N : Type} [Group N] (spin : N ≃* P.M)
    (rho : OrdinaryIrreducibleCharacter N) (delta : MulAut N)
    (hocc : Irr.LiesAbove P.M.subtype
      (Irr.ofOrdinary (rho.pullbackOfEquiv spin.symm)) (P.character P.s i))
    (hform : ∀ g : P.H, ∃ m : P.M,
      MulAut.conjNormal g = MulAut.conj m ∨
      MulAut.conjNormal g = MulAut.conj m * (spin.symm.trans (delta.trans spin)).symm) :
    ∀ n : P.M, P.character P.s i (n : P.H) =
      rho.character (spin.symm n) + rho.character (delta (spin.symm n)) := by
  have h := (original_regular_pair P i (Irr.ofOrdinary (rho.pullbackOfEquiv spin.symm))
    hocc (spin.symm.trans (delta.trans spin)) hform).2
  intro n
  have hn := h n
  change P.character P.s i (n : P.H) = rho.character (spin.symm n) +
    rho.character (spin.symm (spin (delta (spin.symm n)))) at hn
  simpa only [MulEquiv.symm_apply_apply] using hn

set_option pp.maxSteps 20000 in
#check original_regular_pair
set_option pp.maxSteps 20000 in
#check original_spin_restriction
end Feit.B3OriginalRegularRestrictionR49
