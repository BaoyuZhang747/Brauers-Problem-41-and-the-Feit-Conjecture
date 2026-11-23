import Feit.E7ToralTwoPrimeCarrierMatchedR54
import Feit.FiniteCyclicCentralCharacter

/-! Choose the same upper character's published Brauer matrices and derive
their full-centralizer scalar from the original normal-character trace and
the actual product-line value. No upper matrix scalar or matched pair is
supplied. The phase and lower carrier are constructed by the passed two-prime
engine. Actual E7 field/actor/product-line population remains upstream. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7ToralBrauerCarrierR54
open E7ToralRawCarrierR54

theorem extension_brauer_scalar
    {A : Type} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (theta : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary theta))
    (hA : BrauerRealisationInput A)
    (M : Subgroup A) (hMN : M ≤ N)
    (hcentral : Subgroup.centralizer (N : Set A) ≤ M)
    (beta : M →* ℂˣ)
    (htrace : ∀ d : Subgroup.centralizer (N : Set A),
      theta.character ⟨d, hMN (hcentral d.property)⟩ =
        theta.character 1 * (beta ⟨d, hcentral d.property⟩ : ℂ))
    (d : Subgroup.centralizer (N : Set A))
    (w : Fin X.val.realization.degree → cyclotomicClosure) :
    (hA.realise X.val.realization).representation (d : A) w =
      (LinearCharacterGalois.closure beta ⟨d, hcentral d.property⟩ : cyclotomicClosure) • w := by
  let R := (hA.realise X.val.realization).representation
  have hRn (n : N) : (R.character (n : A) : ℂ) = theta.character n :=
    ((hA.realise X.val.realization).affords (n : A)).trans
      ((congrFun X.val.realization_character (n : A)).trans (X.property n))
  have hCN : Subgroup.centralizer (N : Set A) ≤ N := hcentral.trans hMN
  have hline : (FiniteCyclicCentralCharacter.line N hCN theta) d =
      beta ⟨d, hcentral d.property⟩ := by
    apply Units.ext
    rw [FiniteCyclicCentralCharacter.line_coe, htrace d, theta.character_one]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr theta.degree_pos.ne')
  have hclosure :
      LinearCharacterGalois.closure (FiniteCyclicCentralCharacter.line N hCN theta) d =
        LinearCharacterGalois.closure beta ⟨d, hcentral d.property⟩ := by
    apply Units.ext
    apply Subtype.ext
    simp only [LinearCharacterGalois.closure_coe]
    exact congrArg Units.val hline
  have hs := FiniteCyclicCentralCharacter.scalar N hCN theta R hRn d w
  rw [hclosure] at hs
  exact hs

variable {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : OrdinaryIrreducibleCharacter N)
    (X : CharacterExtensions N (Irr.ofOrdinary theta))
    (hA : BrauerRealisationInput A)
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

/- The exact X is retained, and Brauer chooses its matrices. The scalar
input is only the normal character's actual central trace on the product line. -/
include hA hu hv hcop hcard hX hvalues hgenerate hperiodU hperiodV hfixU hfixV
  hzE hzbase hrU hrV in
theorem exists_pair_from_central_trace
    (family : ∀ j : Fin (u * v), RawCarrier N phi (u * v) m K z j)
    (htrace : ∀ (j : Fin (u * v)) (d : Subgroup.centralizer (N : Set A)),
      theta.character ⟨d, (family j).proper.le ((family j).centralizer_le d.property)⟩ =
        theta.character 1 *
          ((family j).beta ⟨d, (family j).centralizer_le d.property⟩ : ℂ)) :
    ∃ j : Fin (u * v),
      ∃ P : CyclotomicMatchedPairData N
        (CyclicNormCarrier.carrier (family j).subgroup (family j).lift)
        theta (conjugationImage N),
        P.alpha.field = K ∧ P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hA.realise X.val.realization).representation ∧
        P.lowerDimension = 1 ∧
        HEq P.lower (CyclotomicLinearCharacter.representation ((family j).line hgen hcard)) ∧
        N ⊓ CyclicNormCarrier.carrier (family j).subgroup (family j).lift =
          (family j).subgroup := by
  let R := (hA.realise X.val.realization).representation
  have hR (g : A) : (R.character g : ℂ) = X g :=
    ((hA.realise X.val.realization).affords g).trans
      (congrFun X.val.realization_character g)
  exact E7ToralTwoPrimeCarrierMatchedR54.exists_matched_pair N theta X hA R hR
    K E hKE hE phi hgen u v m hu hv hcop hcard hX hvalues
    tauU tauV hgenerate hperiodU hperiodV hfixU hfixV z hzE hzbase hrU hrV
    family (fun j d w => extension_brauer_scalar N theta X hA (family j).subgroup
      (family j).proper.le (family j).centralizer_le (family j).beta (htrace j) d w)

end Feit.E7ToralBrauerCarrierR54
