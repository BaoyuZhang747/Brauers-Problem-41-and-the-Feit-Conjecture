import Feit.B3PairedStabilizerR44
import Feit.VirtualDeterminant

/-! The first original step of exc:e7-diagonal-pair. Stability of the
literal pair sum gives the two possible field actions by irreducible
character independence. The precise diagonal/field stabilizer factorization
of Cabanes--Spath then rules out interchange. The structural automorphism
normal form identifies the full actor, not a smaller selected subgroup. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7DiagonalPairFieldActorR44
open CyclicAutomorphismAmbient

variable {N : Type*} [Group N] [Fintype N]
    (phi delta : MulAut N) (rho : OrdinaryIrreducibleCharacter N)

/-- The published factorization, expressed on the actual diagonal and
field subgroups after inner invariance. It is not a field-fixation premise. -/
def DiagonalFieldFactorization : Prop :=
  ∀ u : Subgroup.zpowers delta, ∀ v : Subgroup.zpowers phi,
    v.val * u.val ∈ characterStabilizer (Irr.ofOrdinary rho) →
      u.val ∈ characterStabilizer (Irr.ofOrdinary rho) ∧
      v.val ∈ characterStabilizer (Irr.ofOrdinary rho)

theorem field_mem_pair
    (hsum : ∀ n, rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n)) :
    (∀ n, rho.character (phi n) = rho.character n) ∨
      (∀ n, rho.character (phi n) = rho.character (delta n)) := by
  classical
  let chi : Irr N := Irr.ofOrdinary rho
  let psi : Irr N := Irr.ofOrdinary (rho.pullbackOfEquiv delta)
  let chiF : Irr N := Irr.ofOrdinary (rho.pullbackOfEquiv phi)
  let psiF : Irr N := Irr.ofOrdinary (rho.pullbackOfEquiv (phi.trans delta))
  have hv : (Finsupp.single chiF 1 + Finsupp.single psiF 1 : VirtualCharacter N) =
      Finsupp.single chi 1 + Finsupp.single psi 1 := by
    apply VirtualCharacter.character_injective
    funext n
    simp only [VirtualCharacter.character_add, VirtualCharacter.character_single,
      Pi.add_apply, Int.cast_one, one_mul]
    change rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n)
    exact hsum n
  have hp : chiF = chi ∨ chiF = psi := by
    by_contra hn
    push_neg at hn
    have he := congrArg (fun v : VirtualCharacter N => v chiF) hv
    by_cases hsame : psiF = chiF <;>
      simp [Finsupp.single_apply, hn.1, hn.2, Ne.symm hn.1, Ne.symm hn.2, hsame] at he
  rcases hp with hp | hp
  · exact Or.inl (fun n => congrArg (fun c : Irr N => c n) hp)
  · exact Or.inr (fun n => congrArg (fun c : Irr N => c n) hp)

theorem field_fixed
    (hfactor : DiagonalFieldFactorization phi delta rho)
    (hsquare : ∃ n : N, delta * delta = MulAut.conj n)
    (hne : ¬ ∀ n, rho.character (delta n) = rho.character n)
    (hsum : ∀ n, rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n)) :
    ∀ n, rho.character (phi n) = rho.character n := by
  rcases field_mem_pair phi delta rho hsum with hf | hf
  · exact hf
  · exfalso
    apply hne
    apply (hfactor ⟨delta, Subgroup.mem_zpowers delta⟩
      ⟨phi, Subgroup.mem_zpowers phi⟩ ?_).1
    intro n
    change rho.character (phi (delta n)) = rho.character n
    rw [hf]
    obtain ⟨a, ha⟩ := hsquare
    have he := congrArg (fun d : MulAut N => d n) ha
    change delta (delta n) = a * n * a⁻¹ at he
    rw [he]
    exact rho.character_conj n a

theorem full_stabilizer
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (hfactor : DiagonalFieldFactorization phi delta rho)
    (hsquare : ∃ n : N, delta * delta = MulAut.conj n)
    (hne : ¬ ∀ n, rho.character (delta n) = rho.character n)
    (hsum : ∀ n, rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n)) :
    characterStabilizer (Irr.ofOrdinary rho) =
      (CyclicLiftSourceTransportR14.action phi).range :=
  B3PairedStabilizerR44.stabilizer_eq_action_range phi delta (Irr.ofOrdinary rho)
    hform (field_fixed phi delta rho hfactor hsquare hne hsum) hne

end Feit.E7DiagonalPairFieldActorR44
