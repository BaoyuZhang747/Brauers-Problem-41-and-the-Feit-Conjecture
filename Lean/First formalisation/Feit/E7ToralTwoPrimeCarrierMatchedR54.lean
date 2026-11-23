import Feit.E7ToralRawCarrierR54
import Feit.E7ToralOriginalReturnPhaseR51
import Feit.CyclicNormCommonReturn

/-! The missing executable same-X two-prime carrier composition.
The actual extension and its established conductor are upstream data.
No phase, lower line, common-return package or matched pair is supplied:
one phase is selected from X, the corresponding raw Lang lift is used,
and both matrix returns are derived for the original upper representation.
This is an original-branch constructor, not a full E7 family dispatcher. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7ToralTwoPrimeCarrierMatchedR54
open E7ToralRawCarrierR54

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary theta))
    (hA : BrauerRealisationInput A) {r : ℕ}
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ g : A, (R.character g : ℂ) = X g)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (phi : A)
    (hgen : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N phi))
    (u v m : ℕ) (hu : 0 < u) (hv : 0 < v) (hcop : u.Coprime v)
    (hcard : Nat.card (A ⧸ N) = (u * v) * m)
    (hX : X.val.field ≤ E)
    (hvalues : ∀ b : (N ⊔ Subgroup.zpowers (phi ^ (u * v)) : Subgroup A),
      X (b : A) ∈ K)
    (tauU tauV : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgenerate :
      Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tauU) ⊔
      Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tauV) = ⊤)
    (hperiodU : (CyclicNormGaloisRestriction.restriction K E hKE hE tauU) ^ u = 1)
    (hperiodV : (CyclicNormGaloisRestriction.restriction K E hKE hE tauV) ^ v = 1)
    (hfixU : ∀ x : cyclotomicClosure, x ^ v = 1 → tauU.val x = x)
    (hfixV : ∀ x : cyclotomicClosure, x ^ u = 1 → tauV.val x = x)
    (z : cyclotomicClosureˣ) (hzE : (z : ℂ) ∈ E)
    (hzbase : (((z : cyclotomicClosure) ^ (u * v)) : ℂ) ∈ K)
    (hrU : IsPrimitiveRoot
      (CyclotomicKummerCocycle.ratio z tauU.val : cyclotomicClosure) u)
    (hrV : IsPrimitiveRoot
      (CyclotomicKummerCocycle.ratio z tauV.val : cyclotomicClosure) v)

/- The same original upper model is retained, with one genuine lower
line and its exact field. The existential phase precedes every sigma. -/
include hR hA hu hv hcop hcard hX hvalues hgenerate hperiodU hperiodV hfixU hfixV
  hzE hzbase hrU hrV in
theorem exists_matched_pair
    (family : ∀ j : Fin (u * v), RawCarrier N phi (u * v) m K z j)
    (hscalar : ∀ (j : Fin (u * v)) (d : Subgroup.centralizer (N : Set A))
      (w : Fin r → cyclotomicClosure),
      R (d : A) w =
        (LinearCharacterGalois.closure (family j).beta
          ⟨(d : A), (family j).centralizer_le d.property⟩ : cyclotomicClosure) • w) :
    ∃ j : Fin (u * v),
      ∃ P : CyclotomicMatchedPairData N
        (CyclicNormCarrier.carrier (family j).subgroup (family j).lift)
        theta (conjugationImage N),
        P.alpha.field = K ∧ P.upperDimension = r ∧ HEq P.upper R ∧
        P.lowerDimension = 1 ∧
        HEq P.lower (CyclotomicLinearCharacter.representation ((family j).line hgen hcard)) ∧
        N ⊓ CyclicNormCarrier.carrier (family j).subgroup (family j).lift =
          (family j).subgroup := by
  have htheta : (Irr.ofOrdinary theta).field ≤ K := by
    apply characterField_le_iff.mpr
    intro n
    rw [← X.property n]
    exact hvalues ⟨(n : A), (show N ≤ N ⊔ Subgroup.zpowers (phi ^ (u * v)) from
      le_sup_left) n.property⟩
  obtain ⟨j, ht, hphase⟩ := E7ToralOriginalReturnPhaseR51.exists_original_phase
    N (Irr.ofOrdinary theta) X K E hKE hE htheta hA phi hgen
    u v m hu hv hcop hcard hX hvalues tauU tauV hgenerate hperiodU hperiodV
    hfixU hfixV z hzE hzbase hrU hrV
  let D := family j
  have returns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (D.alpha hgen hcard).field sigma →
        Nonempty (CyclotomicCommonReturn N (CyclicNormCarrier.carrier D.subgroup D.lift)
          R (CyclotomicLinearCharacter.representation (D.line hgen hcard)) sigma) := by
    intro sigma hfix
    have hfixK : FixesFieldInCyclotomicClosure K sigma := by
      simpa only [D.alpha_field hgen hcard] using hfix
    let delta : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup :=
      ⟨sigma, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr (fun x hx =>
        hfixK x ((IntermediateField.mem_restrict (hKE.trans hE) x).mp hx))⟩
    let ell := CyclicNormExtensionReturns.returnLine N (Irr.ofOrdinary theta) X
      K (hKE.trans hE) htheta hA delta
    have hbeta : LinearCharacterGalois.coefficient sigma D.beta = D.beta := by
      apply MonoidHom.ext
      intro x
      apply Units.ext
      rw [LinearCharacterGalois.coefficient_coe]
      have hf := hfixK (LinearCharacterGalois.closure D.beta x)
        (by
          rw [LinearCharacterGalois.closure_coe]
          exact (le_of_eq D.field) (mem_characterField (fun t => (D.beta t : ℂ)) x))
      rw [hf, LinearCharacterGalois.closure_coe]
    have hgenValue : ell (QuotientGroup.mk' N D.lift) =
        CyclotomicKummerCocycle.complexRatio (z ^ j.val) sigma := by
      rw [D.lift_quotient]
      have he := congrArg (fun f => f delta (QuotientGroup.mk' N phi)) hphase
      exact he.trans (CyclotomicKummerCocycle.line_generator hgen
        K (hKE.trans hE) (z ^ j.val) ht delta)
    have hY := CyclicNormCarrier.coefficient_line_return N D.subgroup D.lift D.proper.le
      D.lift_centralizes (D.power_mem hgen hcard) D.beta (z ^ j.val)
      (D.value_power hgen hcard) sigma ell hbeta hgenValue
    exact CyclicNormCommonReturn.commonReturn N (Irr.ofOrdinary theta) X
      K (hKE.trans hE) htheta hA R hR
      (CyclicNormCarrier.carrier D.subgroup D.lift) (D.line hgen hcard) delta hY
  let P := cyclotomicMatchedPairOfRepresentations N
    (CyclicNormCarrier.carrier D.subgroup D.lift) theta (D.alpha hgen hcard)
    (D.geometry hgen hcard) R (CyclotomicLinearCharacter.representation (D.line hgen hcard))
    (fun n => (hR (n : A)).trans (X.property n))
    (D.lower_affords hgen hcard) D.scalarCharacter
    (hscalar j) (D.lower_scalar hgen hcard) returns
  exact ⟨j, P, D.alpha_field hgen hcard, rfl, HEq.rfl, rfl, HEq.rfl,
    D.intersection hgen hcard⟩

end Feit.E7ToralTwoPrimeCarrierMatchedR54
