import Feit.B3OriginalJordanComponentR49

/-! The original regular-series supplier may use any scalar lift of the
canonical rational parameter. The same central-twist dictionary restricts
that lift to the identical Spin class function. Thus precise published
regular-series exhaustion supplies an actual canonical-family occurrence,
without assuming the two-term restriction or the faithful sign. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalCanonicalFamilyR49
open B3OriginalJordanTwistR44

variable {K D H U W I : Type} [Field K] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U:=U) (W:=W) (I:=I) iota sigma F s M)

theorem original_scalar_restriction (c : Kˣ) (hc : sigma c=c) (i : I) (n : M) :
    J.character (iota c*s) (J.centralLabel c i) (n : H)=J.character s i (n : H) := by
  have he := J.central_character c hc i (n : H)
  have hn : QuotientGroup.mk' M (n : H)=1 :=
    (QuotientGroup.eq_one_iff (n : H)).mpr n.property
  simpa only [hn,map_one,Units.val_one,one_mul] using he

/-- A scalar lift is normalized using the actual central-label permutation. -/
theorem original_canonical_occurrence (c : Kˣ) (hc : sigma c=c) (i : I)
    (rho : Irr M) (hocc : Irr.LiesAbove M.subtype rho (J.character (iota c*s) i)) :
    Irr.LiesAbove M.subtype rho (J.character s ((J.centralLabel c).symm i)) := by
  have he : ((J.character (iota c*s) i : H → ℂ) ∘ M.subtype)=
      ((J.character s ((J.centralLabel c).symm i) : H → ℂ) ∘ M.subtype) := by
    funext n
    have hh := original_scalar_restriction iota sigma F s M J c hc
      ((J.centralLabel c).symm i) n
    simpa only [Equiv.apply_symm_apply,Function.comp_apply,Subgroup.subtype_apply] using hh
  change characterInnerProduct (rho : M → ℂ)
    ((J.character s ((J.centralLabel c).symm i) : H → ℂ) ∘ M.subtype) ≠ 0
  rw [←he]
  exact hocc

/-- This is the precise GM regular-series exhaustion input: a scalar lift,
not a canonical pair assignment or a two-term restriction conclusion. -/
theorem original_canonical_family (rho : Irr M)
    (hcover : ∃ c : Kˣ, sigma c=c ∧ ∃ i : I,
      Irr.LiesAbove M.subtype rho (J.character (iota c*s) i)) :
    ∃ i : I, Irr.LiesAbove M.subtype rho (J.character s i) := by
  obtain ⟨c,hc,i,hi⟩ := hcover
  exact ⟨(J.centralLabel c).symm i,
    original_canonical_occurrence iota sigma F s M J c hc i rho hi⟩

set_option pp.maxSteps 20000 in
#check original_scalar_restriction
set_option pp.maxSteps 20000 in
#check original_canonical_occurrence
set_option pp.maxSteps 20000 in
#check original_canonical_family
end Feit.B3OriginalCanonicalFamilyR49
