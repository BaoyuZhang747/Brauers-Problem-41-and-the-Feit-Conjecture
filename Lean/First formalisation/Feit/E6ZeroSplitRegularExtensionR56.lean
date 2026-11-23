import Feit.E6ZeroDiagonalFixedRhoR56
import Feit.SourceAbelianTwoCharacterCoordinates
import Feit.VirtualInflation
import Feit.ComponentQuotientDescent
import Feit.CharacterHom

/-! Original ZERO EZ5-1 split regular-embedding application.
CS3.9 supplies ordinary extension on the actual regular group and its
character stabilizer. This file derives invariance of the SAME inflated rho,
then descends that extension through the actual commuting quotient square.
Kernel triviality is derived from the extension's full normal trace, using
retained character equivalence; it is not a supplied descent outcome.
The regular-embedding/actor model and exact CS applicability remain internal.
No value field, coefficient return, chosen alpha/X or matched pair is supplied
by the cited ordinary extension input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSplitRegularExtensionR56
open CharacterExtensions AbelianTwoSemidirectGeometry E6ZeroFixedCharacterActorR55

section Descent
variable {At A : Type} [Group At] [Group A] [Finite At]
    (Nt : Subgroup At) (N : Subgroup A)
    (pi : At →* A) (hpi : Function.Surjective pi)
    (piN : Nt →* N) (hpiN : Function.Surjective piN)
    (hsquare : ∀ n : Nt, (piN n : A) = pi (n : At))
    (hkernel : pi.ker ≤ Nt)

include hpi hsquare hkernel in
/-- The original regular extension descends to the exact rho, preserving
all its values at the quotient map. No kernel-triviality outcome is assumed. -/
theorem descend_same_extension (rho : Irr N)
    (X : CharacterExtensions Nt (VirtualCharacter.inflateIrr piN hpiN rho)) :
    ∃ Y : CharacterExtensions N rho, ∀ a : At, Y.val (pi a) = X.val a := by
  let sigma := rho.realization.pullback piN hpiN
  let tau := X.val.realization.representation.comp Nt.subtype
  letI : Representation.IsIrreducible sigma.representation := sigma.irreducible
  have hchar : sigma.representation.character = Representation.character tau := by
    funext n
    change rho.realization.character (piN n) = X.val.realization.character (n : At)
    rw [rho.realization_character, X.val.realization_character, X.property,
      VirtualCharacter.inflateIrr_apply]
  obtain ⟨e0⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    sigma.representation tau hchar
  let e := e0.symm
  have hker : pi.ker ≤ X.val.realization.representation.ker := by
    intro a ha
    let n : Nt := ⟨a, hkernel ha⟩
    have hn : piN n = 1 := by
      apply Subtype.ext
      exact (hsquare n).trans ha
    have hs : sigma.representation n = 1 := by
      change rho.realization.representation (piN n) = 1
      rw [hn, map_one]
    change X.val.realization.representation a = 1
    apply LinearMap.ext
    intro v
    apply e.injective
    have he : e.toLinearEquiv (X.val.realization.representation a v) =
        sigma.representation n (e.toLinearEquiv v) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap n v
    simpa only [hs, Module.End.one_apply] using he
  let psi := X.val.realization.descend pi hpi hker
  have hvalues (a : At) : psi.character (pi a) = X.val a :=
    (X.val.realization.descend_character_apply pi hpi hker a).trans
      (congrFun X.val.realization_character a)
  have hext : ∀ n : N, psi.character (n : A) = rho n := by
    intro n
    obtain ⟨nt, rfl⟩ := hpiN n
    rw [hsquare, hvalues, X.property, VirtualCharacter.inflateIrr_apply]
  exact ⟨⟨Irr.ofOrdinary psi, hext⟩, hvalues⟩
end Descent

/-- Apply the precise split regular-group extension clause after deriving
full stabilizer membership for the SAME inflated bottom character. -/
theorem split_extendible
    {D O P At : Type} [Group D] [Group O] [Group P] [Group At]
    [Finite D] [Finite O] [Finite P] [Finite At]
    (action : O × P →* MulAut D)
    (Nt : Subgroup At) [Nt.Normal]
    (pi : At →* Ambient action) (hpi : Function.Surjective pi)
    (piN : Nt →* normalN action) (hpiN : Function.Surjective piN)
    (hsquare : ∀ n : Nt, (piN n : Ambient action) = pi (n : At))
    (hkernel : pi.ker ≤ Nt)
    (hCS : ∀ eta : Irr Nt,
      (∀ a : At, ∀ n : Nt, eta (MulAut.conjNormal a n) = eta n) →
        Nonempty (CharacterExtensions Nt eta))
    (rho : Irr D) (hinv : ∀ e d, rho (action e d) = rho d) :
    Nonempty (CharacterExtensions (normalN action) (bottomCharacter action rho)) := by
  let theta := bottomCharacter action rho
  let eta := VirtualCharacter.inflateIrr piN hpiN theta
  have hnatural (a : At) (n : Nt) :
      piN (MulAut.conjNormal a n) = MulAut.conjNormal (pi a) (piN n) := by
    apply Subtype.ext
    rw [hsquare]
    simp only [MulAut.conjNormal_apply, hsquare, map_mul, map_inv]
  have hfix (a : At) (n : Nt) : eta (MulAut.conjNormal a n) = eta n := by
    simp only [eta, VirtualCharacter.inflateIrr_apply, hnatural]
    exact bottomCharacter_invariant action rho hinv (pi a) (piN n)
  obtain ⟨X⟩ := hCS eta hfix
  obtain ⟨Y, hY⟩ := descend_same_extension Nt (normalN action) pi hpi
    piN hpiN hsquare hkernel theta X
  exact ⟨Y⟩

/-- Original chi selects one rho with its field, invariance and extension fiber. -/
theorem exists_original_rho_and_extension
    {D O P At : Type} [Group D] [Group O] [Group P] [Group At]
    [Finite D] [Finite O] [Finite P] [Finite At]
    (action : O × P →* MulAut D)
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
    (Nt : Subgroup At) [Nt.Normal]
    (quot : At →* Ambient action) (hquot : Function.Surjective quot)
    (quotN : Nt →* normalN action) (hquotN : Function.Surjective quotN)
    (hsquare : ∀ n : Nt, (quotN n : Ambient action) = quot (n : At))
    (hkernel : quot.ker ≤ Nt)
    (hCS : ∀ eta : Irr Nt,
      (∀ a : At, ∀ n : Nt, eta (MulAut.conjNormal a n) = eta n) →
        Nonempty (CharacterExtensions Nt eta)) :
    ∃ rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)),
      (∀ d : D, star (rho d) = rho d) ∧ rho.val.field = chi.field ∧
      rho.val.field = ⊥ ∧ (∀ e d, rho.val (action e d) = rho.val d) ∧
      Nonempty (CharacterExtensions (normalN action) (bottomCharacter action rho.val)) := by
  obtain ⟨rho,hreal,hfield,hrho,hinv,hunique⟩ :=
    E6ZeroDiagonalFixedRhoR56.exists_original_rho S pi hpi hker chi hcentral
      hrational hodd hD hdiagonal action hmap lift hlift hchi
  exact ⟨rho,hreal,hfield,hrho,hinv,split_extendible action Nt quot hquot quotN hquotN hsquare hkernel hCS rho.val hinv⟩


end Feit.E6ZeroSplitRegularExtensionR56
