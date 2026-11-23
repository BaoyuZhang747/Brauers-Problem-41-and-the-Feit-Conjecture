import Feit.OrdinaryCharacterAction
import Feit.ComplementQuotientLines

/-! Original rational-parent invariance: a class character fixed by the
prescribed field generator is fixed by the whole literal split ambient group.
This is the required input for the same-extension conductor construction. -/

noncomputable section
namespace Feit.E7RationalParentInvarianceR43

variable {A : Type} [Group A] (N : Subgroup A) [N.Normal]
  (phi : A) (hsplit : N.IsComplement' (Subgroup.zpowers phi)) (rho : Irr N)

include hsplit in
theorem ambient_fixed (hphi : ∀ n : N, rho (MulAut.conjNormal phi n) = rho n) :
    ∀ g : A, ∀ n : N, rho (MulAut.conjNormal g n) = rho n := by
  let H : Subgroup A := (MulAction.stabilizer (MulAut N) rho).comap
    (MulAut.conjNormal : A →* MulAut N)
  have hN : N ≤ H := by
    intro g hg
    change Irr.automorphism (MulAut.conjNormal g) rho = rho
    apply (Irr.automorphism_eq_self_iff _ rho).mpr
    intro n
    exact rho.apply_conj n ⟨g, hg⟩
  have hp : phi ∈ H := (Irr.automorphism_eq_self_iff _ rho).mpr hphi
  have htop : (⊤ : Subgroup A) ≤ H := by
    rw [← hsplit.sup_eq_top]
    exact sup_le hN (Subgroup.zpowers_le_of_mem hp)
  intro g n
  exact (Irr.automorphism_eq_self_iff _ rho).mp (htop (Subgroup.mem_top g)) n

end Feit.E7RationalParentInvarianceR43
