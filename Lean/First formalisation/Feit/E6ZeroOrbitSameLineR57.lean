import Feit.E6ZeroOrbitFullActorR57
import Feit.E6ZeroSameLineMatchedR55
import Feit.SourceAbelianTwoCharacterCoordinates
import Feit.MatchedTensorNormal

/-! Length-three ZERO assembly on the actual S-by-E ambient group.
The SAME descended upper supplies its normal trace and irreducibility.
The actual three-label actor supplies the full stabilizer, not full-Aut
surjectivity of S-by-E. In this branch the manuscript omits Delta: the
existing same-line assembler is applied with Delta=bottom. The existing
lower line Y and its canonical-return comparison are never reselected. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitSameLineR57
open AbelianTwoSemidirectGeometry

variable {Q S O P : Type} [Group Q] [Group S] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite S] [Finite O] [Finite P]
  (psi : O × P →* MulAut S)

/-- Trace of the actual descended extension on the literal normal embedding. -/
theorem upper_normal_values (rho : Irr S)
    (upper : CharacterExtensions (normalN psi) (bottomCharacter psi rho)) :
    ∀ s, upper.val (SemidirectProduct.inl s) = rho s := by
  intro s
  have h := upper.property (normalEquiv psi s)
  have hcoe : ((normalEquiv psi s : normalN psi) : Ambient psi) =
      SemidirectProduct.inl s := rfl
  simpa only [bottomCharacter_apply, MulEquiv.symm_apply_apply, hcoe] using h

/-- Irreducibility is derived for the very realization used downstream. -/
theorem upper_normal_irreducible (rho : Irr S)
    (upper : CharacterExtensions (normalN psi) (bottomCharacter psi rho)) :
    Representation.IsIrreducible
      (upper.val.realization.representation.comp (normalN psi).subtype) := by
  let theta := bottomCharacter psi rho
  letI := theta.realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq theta.realization.representation
    (upper.val.realization.representation.comp (normalN psi).subtype)
  funext n
  change theta.realization.character n = upper.val.realization.character (n : Ambient psi)
  rw [Irr.realization_character, Irr.realization_character]
  exact (upper.property n).symm

/-- The exact original lower intersection is L, with no diagonal factor.
Canonical phase/field hypotheses here are intermediate outputs for this
same Y; the subsequent split/twisted construction must derive them. -/
theorem from_same_line
    (rho : Irr S)
    (upper : CharacterExtensions (normalN psi) (bottomCharacter psi rho))
    (H L : Subgroup (Ambient psi)) [IsMulCommutative L]
    (hLS : L ≤ normalN psi) (hLH : L ≤ H)
    (hHL : H ⊓ normalN psi = L) (hNH : normalN psi ⊔ H = ⊤)
    (hnoncomm : ¬ IsMulCommutative (normalN psi))
    (lam : L →* ℂˣ) (Y : H →* ℂˣ)
    (hY : ∀ l : L, Y (Subgroup.inclusion hLH l) = lam l)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hrho : rho.field ≤ K)
    (hLambda : characterField (fun l => (lam l : ℂ)) = K)
    (hXE : upper.val.field ≤ E) (hYE : characterField (fun h => (Y h : ℂ)) ≤ E)
    (hA : BrauerRealisationInput (Ambient psi)) (hH : BrauerRealisationInput H)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : LinearCharacterGalois.coefficient tau.val Y =
      ((CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho)
        upper K (hKE.trans hE) (by simpa only [bottomCharacter_field] using hrho)
        hA tau).comp ((QuotientGroup.mk' (normalN psi)).comp H.subtype)) * Y)
    (j : Ambient psi →* MulAut S) (hj : Function.Injective j)
    (hconj : ∀ b s, SemidirectProduct.inl (j b s) =
      b * SemidirectProduct.inl s * b⁻¹)
    (delta : MulAut S) (labels : Fin 3 → Irr S)
    (hlabels : Function.Injective labels) (hzero : labels 0 = rho)
    (htransport : ∀ k : Fin 3, ∀ s, rho ((delta ^ (k : ℕ)) s) = labels k s)
    (hform : ∀ a : MulAut S, ∃ b : Ambient psi, ∃ k : Fin 3,
      a = j b * delta ^ (k : ℕ))
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = rho (pi q))
    (lift : Ambient psi →* MulAut Q)
    (hlift : ∀ b q, pi (lift b q) = j b (pi q))
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ R : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      R.pair.alpha.field = K ∧ R.pair.alpha.degree = 1 := by
  let i : S →* Ambient psi := SemidirectProduct.inl
  have hv := upper_normal_values psi rho upper
  have hi := E6ZeroOrbitFullActorR57.inner_action i SemidirectProduct.inl_injective j hconj
  have hrange := E6ZeroOrbitFullActorR57.full_stabilizer_range i j hconj rho
    upper.val hv delta labels hlabels hzero htransport hform
  have hSi : i.range = normalN psi := (normalN_eq_range psi).symm
  let e : (L ⊔ ⊥ : Subgroup (Ambient psi)) ≃* L :=
    MulEquiv.subgroupCongr (sup_bot_eq L)
  let beta := lam.comp e.toMonoidHom
  have hCH : L ⊔ ⊥ ≤ H := by simpa only [sup_bot_eq] using hLH
  have hYbeta : ∀ c : (L ⊔ ⊥ : Subgroup (Ambient psi)),
      Y (Subgroup.inclusion hCH c) = beta c := by
    intro c
    exact hY (e c)
  have hbeta : ∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lam l := by
    intro l
    rfl
  have hbetaField : characterField (fun c => (beta c : ℂ)) =
      characterField (fun l => (lam l : ℂ)) :=
    characterField_comp_eq_of_surjective (fun l => (lam l : ℂ)) e e.surjective
  have hc : ∀ l : L, ∀ d : (⊥ : Subgroup (Ambient psi)),
      Commute (l : Ambient psi) (d : Ambient psi) := by
    intro l d
    have hd : (d : Ambient psi) = 1 := d.property
    rw [hd]
    exact Commute.one_right _
  have htheta : (bottomCharacter psi rho).field ≤ K := by
    simpa only [bottomCharacter_field] using hrho
  have hinflate' : ∀ q, chiQ.character q = rho.realization.character (pi q) := by
    simpa only [Irr.realization_character] using hinflate
  have hv' : ∀ s, upper.val (i s) = rho.realization.character s := by
    simpa only [Irr.realization_character] using hv
  exact E6ZeroSameLineMatchedR55.from_same_line
    (normalN psi) (normalN psi) H L ⊥ le_rfl hLS hc hCH
    (by simpa only [sup_bot_eq] using hHL) (sup_bot_eq _) hNH hnoncomm
    lam beta Y hYbeta hbeta hbetaField (bottomCharacter psi rho) upper
    K E hKE hE htheta hLambda hXE hYE hA hH tau hgen hphase
    pi hpi hker chiQ rho.realization hinflate' j hj hrange lift hlift
    i hi hSi (upper_normal_irreducible psi rho upper) hv' hBB hBU

end Feit.E6ZeroOrbitSameLineR57
