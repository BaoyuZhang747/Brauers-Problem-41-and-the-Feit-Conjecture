import Feit.E6ZeroOrbitUpperDescentR57
import Feit.E6ZeroUpperReturnR54

/-! Original ZERO length-three orbit: canonical returns of the SAME descended Y.
The actual equivariant quotient preserves the outer coordinate. Its preimages
transfer the rational odd-middle values of the already selected alpha/X to Y.
The retained subgroup-return theorem then kills Y's canonical middle/graph
returns. No second upper, lower line or return-triviality outcome is supplied.
Actual N/S/series/trace/action and graph-field applicability remain internal.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitCanonicalReturnR57
open AbelianTwoSemidirectGeometry CharacterExtensions E6ZeroOrbitUpperDescentR57

variable {N S O P : Type} [Group N] [Group S] [Group O] [Group P]

/-- The actual quotient trace preserves the prescribed normal field. -/
theorem normal_field_eq (q : N →* S) (hq : Function.Surjective q)
    (chi : Irr N) (rho : Irr S) (htrace : ∀ n, rho (q n) = chi n) :
    rho.field = chi.field := by
  have hv : (fun s => rho s) ∘ q = (fun n => chi n) := funext htrace
  have hf := characterField_comp_eq_of_surjective (fun s => rho s) q hq
  rw [hv] at hf
  exact hf.symm

/-- Rationality is transported along the same q, not assumed for a new rho. -/
theorem rational_base_bound (psi : O × P →* MulAut S)
    (q : N →* S) (hq : Function.Surjective q)
    (chi : Irr N) (rho : Irr S) (htrace : ∀ n, rho (q n) = chi n)
    (hrational : chi.field = ⊥) (K : IntermediateField ℚ ℂ) :
    (bottomCharacter psi rho).field ≤ K := by
  rw [bottomCharacter_field, normal_field_eq q hq chi rho htrace, hrational]
  exact bot_le

variable [Finite N] [Finite S] [Finite O] [Finite P]
    [IsCyclic O] [IsMulCommutative P]

/-- Literal right-coordinate preimages retain the same odd middle and X. -/
theorem middle_values_mem
    (phi : O × P →* MulAut N) (psi : O × P →* MulAut S)
    (q : N →* S)
    (hcompat : ∀ e, q.comp (phi e).toMonoidHom = (psi e).toMonoidHom.comp q)
    (hq : Function.Surjective q) (chi : Irr N) (hrational : chi.field = ⊥)
    (alpha : Irr (N ⋊[oddAction phi] O))
    (halpha : ∀ n, alpha (SemidirectProduct.inl n) = chi n)
    (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
    (Y : Irr (Ambient psi))
    (hvalues : ∀ a, Y (ambientQuotient phi psi q hcompat a) = X.val a)
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (K : IntermediateField ℚ ℂ) :
    ∀ b : middleL psi, Y (b : Ambient psi) ∈ K := by
  have hmiddle : (middleCharacter phi alpha).field = ⊥ :=
    middle_rational_of_real phi chi (middleCharacter phi alpha) hO hL hrational
      (fun x => by simpa only [middleCharacter_apply] using hreal ((middleEquiv phi).symm x))
      (middleCharacter_normalValues phi chi alpha halpha)
  intro b
  obtain ⟨n, hn⟩ := hq (b : Ambient psi).left
  let a : middleL phi := ⟨⟨n, (b : Ambient psi).right⟩, b.property⟩
  have he : ambientQuotient phi psi q hcompat (a : Ambient phi) = (b : Ambient psi) :=
    SemidirectProduct.ext hn rfl
  have hv := hvalues (a : Ambient phi)
  rw [he, X.property a] at hv
  rw [hv]
  exact (show (middleCharacter phi alpha).field ≤ K by rw [hmiddle]; exact bot_le)
    (mem_characterField (middleCharacter phi alpha : middleL phi → ℂ) a)

/-- Kill both canonical returns of precisely Y, using its transported middle
values and its already derived graph-field bound. This supplies the return
inputs for the same-upper phase/Lang caller without reselecting an extension. -/
theorem canonical_returns
    (phi : O × P →* MulAut N) (psi : O × P →* MulAut S)
    (q : N →* S)
    (hcompat : ∀ e, q.comp (phi e).toMonoidHom = (psi e).toMonoidHom.comp q)
    (hq : Function.Surjective q) (chi : Irr N) (rho : Irr S)
    (htrace : ∀ n, rho (q n) = chi n) (hrational : chi.field = ⊥)
    (alpha : Irr (N ⋊[oddAction phi] O))
    (halpha : ∀ n, alpha (SemidirectProduct.inl n) = chi n)
    (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
    (Y : CharacterExtensions (normalN psi) (bottomCharacter psi rho))
    (hvalues : ∀ a, Y.val (ambientQuotient phi psi q hcompat a) = X.val a)
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi))
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hA : BrauerRealisationInput (Ambient psi)) (gamma : O × P)
    (hgraph : characterField (fun b : involutionGroup psi gamma =>
      Y.val (b : Ambient psi)) ≤ K)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    (∀ b : middleL psi,
      CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho)
        Y K hK (rational_base_bound psi q hq chi rho htrace hrational K) hA sigma
        (QuotientGroup.mk' (normalN psi) (b : Ambient psi)) = 1) ∧
    (∀ b : involutionGroup psi gamma,
      CyclicNormExtensionReturns.returnLine (normalN psi) (bottomCharacter psi rho)
        Y K hK (rational_base_bound psi q hq chi rho htrace hrational K) hA sigma
        (QuotientGroup.mk' (normalN psi) (b : Ambient psi)) = 1) := by
  have hmvalues := middle_values_mem phi psi q hcompat hq chi hrational
    alpha halpha X Y.val hvalues hreal hO hL K
  have hgvalues (b : involutionGroup psi gamma) : Y.val (b : Ambient psi) ∈ K :=
    hgraph (mem_characterField (fun b : involutionGroup psi gamma =>
      Y.val (b : Ambient psi)) b)
  have hm := CyclicNormExtensionReturns.returnLine_trivial_on_subgroup (normalN psi)
    (bottomCharacter psi rho) Y K hK
    (rational_base_bound psi q hq chi rho htrace hrational K) hA
    (middleL psi) (normalN_le_middleL psi) hmvalues sigma
  have hg := CyclicNormExtensionReturns.returnLine_trivial_on_subgroup (normalN psi)
    (bottomCharacter psi rho) Y K hK
    (rational_base_bound psi q hq chi rho htrace hrational K) hA
    (involutionGroup psi gamma) (normalN_le_involutionGroup psi gamma) hgvalues sigma
  constructor
  · intro b
    exact DFunLike.congr_fun hm
      (QuotientGroup.mk' ((normalN psi).subgroupOf (middleL psi)) b)
  · intro b
    exact DFunLike.congr_fun hg
      (QuotientGroup.mk' ((normalN psi).subgroupOf (involutionGroup psi gamma)) b)

end Feit.E6ZeroOrbitCanonicalReturnR57
