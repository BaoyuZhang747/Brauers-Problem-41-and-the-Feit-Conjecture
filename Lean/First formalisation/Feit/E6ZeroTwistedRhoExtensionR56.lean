import Feit.E6ZeroDiagonalFixedRhoR56
import Feit.E6ZeroOuterCoordinatePeriodsR55
import Feit.SourceAbelianTwoCharacterCoordinates

/-! Original ZERO Step5, twisted type. The actual C_(2f) coordinate gives
cyclicity of Ambient/normalN. Retained cyclic extension supplies the exact
extension fiber of SAME rho; no extension outcome or upstairs h^f=1 is assumed.
The second theorem selects rho once from original chi and uses that same rho.
Original diagonal-fixedness, rationality and actual action/lift/cover data
remain internal; series/CE and matched geometry are subsequent applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroTwistedRhoExtensionR56
open AbelianTwoSemidirectGeometry CharacterExtensions E6ZeroFixedCharacterActorR55

variable {D O P : Type} [Group D] [Group O] [Group P]
  [Finite D] [Finite O] [Finite P]
  (action : O × P →* MulAut D)

/-- Use actual outer coordinates for quotient cyclicity, retaining the SAME rho. -/
theorem twisted_extendible (f : ℕ) [NeZero f]
    (coords : O × P ≃* Multiplicative (ZMod (2*f)))
    (rho : Irr D) (hinv : ∀ e d, rho (action e d) = rho d) :
    Nonempty (CharacterExtensions (normalN action) (bottomCharacter action rho)) := by
  let eqv : Ambient action ⧸ normalN action ≃* Multiplicative (ZMod (2*f)) :=
    (E6ZeroOuterCoordinatePeriodsR55.outerQuotient action).trans coords
  letI : IsCyclic (Ambient action ⧸ normalN action) :=
    isCyclic_of_surjective eqv.symm.toMonoidHom eqv.symm.surjective
  exact CyclicIrreducibleExtension.nonempty_characterExtensions (normalN action)
    (bottomCharacter action rho) (bottomCharacter_invariant action rho hinv)

/-- Original chi selects one rho with its field, invariance and extension fiber. -/
theorem exists_original_rho_and_extension
    (S : Subgroup D) [S.Normal]
    {Q : Type} [Group Q]
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
    (hrational : chi.field = ⊥)
    [IsCyclic (D ⧸ S)] (hodd : Odd (Nat.card (D ⧸ S)))
    (hD : BrauerRealisationInput D)
    (hdiagonal : ∀ d : D, ∀ s : S,
      (simpleCharacter S pi hpi hker chi hcentral).character (conjugationAction S d s) =
        (simpleCharacter S pi hpi hker chi hcentral).character s)
    (hmap : ∀ e, S.map (action e).toMonoidHom = S)
    (lift : O × P → MulAut Q)
    (hlift : ∀ e q, pi (lift e q) = subgroupAut S (action e) (hmap e) (pi q))
    (hchi : ∀ e q, chi.character (lift e q) = chi.character q)
    (f : ℕ) [NeZero f] (coords : O × P ≃* Multiplicative (ZMod (2*f))) :
    ∃ rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)),
      (∀ d : D, star (rho d) = rho d) ∧ rho.val.field = chi.field ∧
      rho.val.field = ⊥ ∧ (∀ e d, rho.val (action e d) = rho.val d) ∧
      Nonempty (CharacterExtensions (normalN action) (bottomCharacter action rho.val)) := by
  obtain ⟨rho,hreal,hfield,hrho,hinv,hunique⟩ :=
    E6ZeroDiagonalFixedRhoR56.exists_original_rho S pi hpi hker chi hcentral
      hrational hodd hD hdiagonal action hmap lift hlift hchi
  exact ⟨rho,hreal,hfield,hrho,hinv,twisted_extendible action f coords rho.val hinv⟩

end Feit.E6ZeroTwistedRhoExtensionR56
