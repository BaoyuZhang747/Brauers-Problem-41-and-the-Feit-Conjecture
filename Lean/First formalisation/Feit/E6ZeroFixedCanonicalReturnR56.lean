import Feit.E6ZeroFixedSameLineR55
import Feit.E6ZeroUpperReturnR54

/-! Canonical return of the SAME original fixed E6 character.
The existing rational-middle and literal graph-restriction arguments are
applied directly to the canonical return line of the prescribed rho/alpha/X.
No independently chosen return line or return-triviality output is supplied.
The actual original character/series and graph-field applicability remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroFixedCanonicalReturnR56
open AbelianTwoSemidirectGeometry CharacterExtensions E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55

variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (phi : O × P →* MulAut D)
  (pi : Q →* S) (hpi : Function.Surjective pi)
  (hker : pi.ker = Subgroup.center Q)
  (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
  (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)))
  (hrational : rho.val.field = ⊥)
  (alpha : Irr (D ⋊[oddAction phi] O))
  (halpha : ∀ d : D, alpha (SemidirectProduct.inl d) = rho.val d)
  (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (hA : BrauerRealisationInput (Ambient phi))
  (sigma : (IntermediateField.restrict hK).fixingSubgroup)

/-- Rationality of the SAME odd-middle character kills its canonical return. -/
theorem canonical_middle_return_one
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL phi)) :
    ∀ b : middleL phi,
      CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val)
        (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha)
        K hK (rational_base_bound phi rho.val hrational K) hA sigma
        (QuotientGroup.mk' (normalN phi) (b : Ambient phi)) = 1 := by
  let X0 := SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha
  have hmiddle : (middleCharacter phi alpha).field = ⊥ :=
    middle_rational_of_real phi rho.val (middleCharacter phi alpha) hO hL hrational
      (fun x => by simpa only [middleCharacter_apply] using hreal ((middleEquiv phi).symm x))
      (middleCharacter_normalValues phi rho.val alpha halpha)
  have hmvalues (b : middleL phi) : X0 (b : Ambient phi) ∈ K := by
    change X (b : Ambient phi) ∈ K
    rw [X.property b]
    exact (show (middleCharacter phi alpha).field ≤ K by rw [hmiddle]; exact bot_le)
      (mem_characterField (middleCharacter phi alpha : middleL phi → ℂ) b)
  have hm := CyclicNormExtensionReturns.returnLine_trivial_on_subgroup (normalN phi)
    (bottomCharacter phi rho.val) X0 K hK (rational_base_bound phi rho.val hrational K)
    hA (middleL phi) (normalN_le_middleL phi) hmvalues sigma
  intro b
  exact DFunLike.congr_fun hm
    (QuotientGroup.mk' ((normalN phi).subgroupOf (middleL phi)) b)

/-- The SAME original upper's actual graph-field bound kills its canonical return. -/
theorem canonical_graph_return_one (gamma : O × P)
    (hgraph : (literalInvolutionRestriction phi rho.val
      (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha) gamma).field ≤ K) :
    ∀ b : involutionGroup phi gamma,
      CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val)
        (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha)
        K hK (rational_base_bound phi rho.val hrational K) hA sigma
        (QuotientGroup.mk' (normalN phi) (b : Ambient phi)) = 1 := by
  let X0 := SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha
  have hgvalues (b : involutionGroup phi gamma) : X0 (b : Ambient phi) ∈ K := by
    rw [literalInvolutionRestriction_field] at hgraph
    have hv := hgraph (mem_characterField
      ((CharacterExtensions.restriction (normalN phi) (bottomCharacter phi rho.val)
        (involutionGroup phi gamma) (normalN_le_involutionGroup phi gamma) X0).val :
          involutionGroup phi gamma → ℂ) b)
    simpa only [CharacterExtensions.restriction_apply] using hv
  have hg := CyclicNormExtensionReturns.returnLine_trivial_on_subgroup (normalN phi)
    (bottomCharacter phi rho.val) X0 K hK (rational_base_bound phi rho.val hrational K)
    hA (involutionGroup phi gamma) (normalN_le_involutionGroup phi gamma) hgvalues sigma
  intro b
  exact DFunLike.congr_fun hg
    (QuotientGroup.mk' ((normalN phi).subgroupOf (involutionGroup phi gamma)) b)

end Feit.E6ZeroFixedCanonicalReturnR56
