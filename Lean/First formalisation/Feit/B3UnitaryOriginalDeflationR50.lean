import Feit.E7A7OriginalCentralSignR44
import Feit.E7A7OriginalCentralFaithfulnessR44
import Feit.ComponentQuotientDescent

/-! The multiplier-one GU3 branch descends the SAME original Spin
character to its actual central quotient. The positive sign is deduced
from the regular constituent and exact central-character dictionary.
The existing native representation descent supplies literal matrices,
trace, degree and field. No kernel/deflated-character/trace outcome is
an input. The original multiplier-one series occurrence remains the
precise published application. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryOriginalDeflationR50

theorem original_positive_deflation
    {F : Type*} [Field F] [Finite F]
    {N H S : Type} [Group N] [Finite N] [Group H] [Group S]
    (embedding : N →* H) (rho : OrdinaryIrreducibleCharacter N) (Theta : Irr H)
    (hocc : Irr.LiesAbove embedding (Irr.ofOrdinary rho) Theta)
    (z : Subgroup.center N) (w : Subgroup.center H)
    (hz : z≠1) (hZ : Nat.card (Subgroup.center N)=2)
    (hzw : embedding z.val=w.val)
    (scalar : Fˣ →* Subgroup.center H) (hscalar : scalar (-1)=w)
    (duality : Fˣ ≃* (Fˣ →* ℂˣ))
    (hcentral : Theta.realization.centralCharacter.comp scalar=duality 1)
    (pi : N →* S) (hpi : Function.Surjective pi)
    (hkernel : pi.ker≤Subgroup.center N) :
    ∃ chi : OrdinaryIrreducibleCharacter S,
      chi.dimension=rho.dimension ∧
      (∀ n : N, chi.character (pi n)=rho.character n) ∧
      chi.field=rho.field := by
  have hpos := (E7A7OriginalCentralSignR44.original_constituent_positive
    embedding (Irr.ofOrdinary rho) Theta hocc z w hzw scalar hscalar duality hcentral).2
  change rho.character z.val/rho.character 1=1 at hpos
  have hzrho : rho.centralCharacter z=1 := by
    apply Units.ext
    rw [rho.centralCharacter_coe_eq_character_div_degree]
    simpa only [rho.character_one,Units.val_one] using hpos
  have htrivial := E7A7OriginalCentralFaithfulnessR44.trivial_center_of_positive
    rho hZ z hz hzrho
  have hker : pi.ker≤rho.representation.ker := by
    intro n hn
    apply (rho.centralCharacter_eq_one_iff ⟨n,hkernel hn⟩).mp
    rw [htrivial]
    rfl
  let chi := rho.descend pi hpi hker
  exact ⟨chi,rfl,
    rho.descend_character_apply pi hpi hker,rho.descend_field pi hpi hker⟩

/-- All action tests use the literal trace of the SAME quotient character.
This connects original Spin field/diagonal deductions to the unitary
quotient endpoint without choosing another character. -/
theorem original_action_transport
    {N S : Type*} [Group N] [Group S]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (rho : OrdinaryIrreducibleCharacter N) (chi : OrdinaryIrreducibleCharacter S)
    (htrace : ∀ n, chi.character (pi n)=rho.character n)
    (alpha : MulAut N) (alphaS : MulAut S)
    (hsquare : ∀ n, pi (alpha n)=alphaS (pi n)) :
    ((∀ n, rho.character (alpha n)=rho.character n) ↔
      ∀ s, chi.character (alphaS s)=chi.character s) ∧
    ((∀ n, rho.character (alpha n)=star (rho.character n)) ↔
      ∀ s, chi.character (alphaS s)=star (chi.character s)) := by
  constructor
  · constructor
    · intro h s
      obtain ⟨n,rfl⟩ := hpi s
      rw [←hsquare,htrace,htrace]
      exact h n
    · intro h n
      rw [←htrace (alpha n),hsquare,h, htrace]
  · constructor
    · intro h s
      obtain ⟨n,rfl⟩ := hpi s
      rw [←hsquare,htrace,htrace]
      exact h n
    · intro h n
      rw [←htrace (alpha n),hsquare,h,htrace]

set_option pp.maxSteps 20000 in
#check original_positive_deflation
set_option pp.maxSteps 20000 in
#check original_action_transport
end Feit.B3UnitaryOriginalDeflationR50
