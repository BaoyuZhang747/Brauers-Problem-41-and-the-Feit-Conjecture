import Feit.SourceAbelianTwoTheoremR2
import Feit.CyclicNormExtensionReturns

/-! Original ZERO EZ6-1 return attachment. The quotient line is the actual
Galois displacement of the SAME upper extension. Rationality of its odd
middle and the already-derived literal involution bound force triviality
on those subgroups. Actual split/twisted power relations then give the
field-part order, including f2=1. The involution field bound is an internal
R2 output, never a new published assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroUpperReturnR54
open AbelianTwoSemidirectGeometry CharacterExtensions

/-- Construct the actual return line and derive its two trivial restrictions
without dividing by potentially zero ordinary character values. -/
theorem quotient_return_data
    {N O P : Type} [Group N] [Group O] [Group P]
    [Finite N] [Finite O] [Finite P] [IsCyclic O] [IsMulCommutative P]
    (phi : O × P →* MulAut N) (rho : Irr N)
    (alpha : Irr (N ⋊[oddAction phi] O))
    (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
    (halpha : ∀ n : N, alpha (SemidirectProduct.inl n) = rho n)
    (hreal : ∀ x, star (alpha x) = alpha x)
    (hO : Odd (Nat.card O)) (hrational : rho.field = ⊥)
    (hL : BrauerRealisationInput (middleL phi))
    (hA : BrauerRealisationInput (Ambient phi))
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (gamma : O × P)
    (hgraph : (literalInvolutionRestriction phi rho
      (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho alpha X halpha) gamma).field ≤ K)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    ∃ ell : Ambient phi ⧸ normalN phi →* ℂˣ,
      Irr.galoisConjugate hA sigma.val X.val =
        X.val.twist (ell.comp (QuotientGroup.mk' (normalN phi))) ∧
      (∀ b : middleL phi, ell (QuotientGroup.mk' (normalN phi) (b : Ambient phi)) = 1) ∧
      ∀ b : involutionGroup phi gamma,
        ell (QuotientGroup.mk' (normalN phi) (b : Ambient phi)) = 1 := by
  let X0 := SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho alpha X halpha
  have htheta : (bottomCharacter phi rho).field ≤ K := by
    rw [bottomCharacter_field, hrational]
    exact bot_le
  have hmiddle : (middleCharacter phi alpha).field = ⊥ :=
    middle_rational_of_real phi rho (middleCharacter phi alpha) hO hL hrational
      (fun x => by simpa only [middleCharacter_apply] using hreal ((middleEquiv phi).symm x))
      (middleCharacter_normalValues phi rho alpha halpha)
  have hmvalues (b : middleL phi) : X0 (b : Ambient phi) ∈ K := by
    change X (b : Ambient phi) ∈ K
    rw [X.property b]
    exact (show (middleCharacter phi alpha).field ≤ K by rw [hmiddle]; exact bot_le)
      (mem_characterField (middleCharacter phi alpha : middleL phi → ℂ) b)
  have hgvalues (b : involutionGroup phi gamma) : X0 (b : Ambient phi) ∈ K := by
    rw [literalInvolutionRestriction_field] at hgraph
    have hv := hgraph (mem_characterField
      ((CharacterExtensions.restriction (normalN phi) (bottomCharacter phi rho)
        (involutionGroup phi gamma) (normalN_le_involutionGroup phi gamma) X0).val :
          involutionGroup phi gamma → ℂ) b)
    simpa only [CharacterExtensions.restriction_apply] using hv
  let ell := CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho)
    X0 K hK htheta hA sigma
  have hret := CyclicNormExtensionReturns.returnLine_smul (normalN phi)
    (bottomCharacter phi rho) X0 K hK htheta hA sigma
  have hm := CyclicNormExtensionReturns.returnLine_trivial_on_subgroup (normalN phi)
    (bottomCharacter phi rho) X0 K hK htheta hA (middleL phi)
    (normalN_le_middleL phi) hmvalues sigma
  have hg := CyclicNormExtensionReturns.returnLine_trivial_on_subgroup (normalN phi)
    (bottomCharacter phi rho) X0 K hK htheta hA (involutionGroup phi gamma)
    (normalN_le_involutionGroup phi gamma) hgvalues sigma
  refine ⟨ell, ?_, ?_, ?_⟩
  · exact (congrArg Subtype.val hret).symm
  · intro b
    have he := DFunLike.congr_fun hm
      (QuotientGroup.mk' ((normalN phi).subgroupOf (middleL phi)) b)
    exact he
  · intro b
    have he := DFunLike.congr_fun hg
      (QuotientGroup.mk' ((normalN phi).subgroupOf (involutionGroup phi gamma)) b)
    exact he

/-- The split field power lies in the rational odd middle, hence its exact
same quotient return has f2-th power one. -/
theorem split_power {A : Type*} [Group A]
    (N B : Subgroup A) [N.Normal] (ell : A ⧸ N →* ℂˣ)
    (hkill : ∀ b : B, ell (QuotientGroup.mk' N (b : A)) = 1)
    (g : A) (f2 : ℕ) (hpower : g ^ f2 ∈ B) :
    ell (QuotientGroup.mk' N g) ^ f2 = 1 := by
  have he := hkill ⟨g ^ f2, hpower⟩
  simpa only [map_pow] using he

/-- In twisted type g^(m*f2)=gamma removes the extra factor two. The SAME
line kills gamma and the odd-middle power g^(2*f2); m is odd. -/
theorem twisted_power {A : Type*} [Group A]
    (N B : Subgroup A) [N.Normal] (ell : A ⧸ N →* ℂˣ)
    (hkill : ∀ b : B, ell (QuotientGroup.mk' N (b : A)) = 1)
    (g gamma : A) (m f2 : ℕ) (hm : Odd m)
    (hpower : g ^ (m * f2) = gamma)
    (hgamma : ell (QuotientGroup.mk' N gamma) = 1)
    (hmiddle : g ^ (2 * f2) ∈ B) :
    ell (QuotientGroup.mk' N g) ^ f2 = 1 := by
  let z := ell (QuotientGroup.mk' N g) ^ f2
  have hz2 : z ^ 2 = 1 := by
    have he := split_power N B ell hkill g (2 * f2) hmiddle
    simpa only [z, ← pow_mul, Nat.mul_comm f2 2] using he
  have hzm : z ^ m = 1 := by
    have he := congrArg (fun x => ell (QuotientGroup.mk' N x)) hpower
    rw [map_pow, map_pow, hgamma] at he
    simpa only [z, ← pow_mul, Nat.mul_comm f2 m] using he
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr hm)
    (orderOf_dvd_iff_pow_eq_one.mpr hz2) (orderOf_dvd_iff_pow_eq_one.mpr hzm)

end Feit.E6ZeroUpperReturnR54
