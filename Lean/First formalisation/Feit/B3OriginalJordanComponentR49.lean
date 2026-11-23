import Feit.B3OriginalRestrictionDataR49
import Feit.B3OriginalJordanTwistR44

/-! The SAME original B3 Jordan family supplies the component census.
Its already checked projection covariance fixes the central and rational
conjugation labels at the original scalar swap. Thus no separately assumed
fixed component action or two-term restriction is imported from E7.
The norm, original rational swap, regular quotient duality and disjoint
Jordan-series dictionary are the precise established/source inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalJordanComponentR49
open EndomorphismFixedPeriodR11 E7A7OriginalSelfTwistsR44
open E7D4OriginalSeriesCensusR45 B3OriginalJordanTwistR44

variable {K D H U W I : Type} [Field K] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : Kˣ →* D) (sigma : MulAut Kˣ) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal] [IsCyclic (H ⧸ M)]
  (J : JordanSource (U:=U) (W:=W) (I:=I) iota sigma F s M)
  (hJ : Function.Injective (J.character s))
  (hminus : sigma (-1) = -1)
  (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
  (hline : J.quotientLine (-1) hminus = lineEquiv (minus sigma hminus))
  (norm : D →* Kˣ) (hnorm : ∀ c : Kˣ, norm (iota c)=c^2)
  (hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : I,
    (J.character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
      J.character s j → ∃ g : D, g*(iota c.val*s)*g⁻¹=s)
  (nw : D) (hnw : F nw=nw) (hswap : nw*s*nw⁻¹=iota (-1)*s)
  (hodd : (-1 : K) ≠ 1)

/-- Original central/conjugation labels are derived from J's same full
uniform projection, before constructing the component source. -/
def originalComponentSource : ComponentSource I id where
  K := K
  D := D
  H := H
  iota := iota
  sigma := sigma
  F := F
  s := s
  M := M
  character := J.character
  hJ := hJ
  hminus := hminus
  lineEquiv := lineEquiv
  norm := norm
  hnorm := hnorm
  hclass := hclass
  nw := nw
  hnw := hnw
  hswap := hswap
  hconjugation := by
    intro hfixed i
    have hc : ∃ c : Kˣ, sigma c=c ∧ nw*s^(2*0+1)*nw⁻¹=iota c*s :=
      ⟨-1,hminus,by simpa only [Nat.mul_zero,Nat.zero_add,pow_one] using hswap⟩
    have hl := conjugation_label_fixed iota sigma F s M J 0 nw hfixed hc i
    have he := J.conjugation_character s nw hfixed i
    simp only [Nat.mul_zero,Nat.zero_add,pow_one] at hl
    simpa only [hl,id_eq] using he
  hcentral := by
    intro i x
    have hl := central_label_fixed iota sigma F s M J (-1) hminus i
    simpa only [hl,hline] using J.central_character (-1) hminus i x
  hodd := hodd
  EN := {rho | ∃ i, Irr.LiesAbove M.subtype rho (J.character s i)}
  hocc := fun i rho hr => ⟨i,hr⟩
  hcover := fun rho hr => hr

include hJ hminus lineEquiv hline norm hnorm hclass nw hnw hswap hodd in
/-- All three regular-restriction inputs of the retained faithful B3
endpoint, now produced from the same original Jordan family. -/
theorem original_family_restriction_data (i : I)
    {N : Type} [Group N] (spin : N ≃* M)
    (rho : OrdinaryIrreducibleCharacter N) (delta : MulAut N)
    (hocc : Irr.LiesAbove M.subtype
      (Irr.ofOrdinary (rho.pullbackOfEquiv spin.symm)) (J.character s i))
    (hform : ∀ g : H, ∃ m : M,
      MulAut.conjNormal g=MulAut.conj m ∨
      MulAut.conjNormal g=MulAut.conj m*(spin.symm.trans (delta.trans spin)).symm) :
    (∀ n : M, J.character s i (n : H)=
      rho.character (spin.symm n)+rho.character (delta (spin.symm n))) ∧
    ∃ R : VirtualCharacter N,
      (∀ n : N, R.character n=J.character s i (spin n : H)) ∧
      (∀ chi : Irr N, R chi ≤ 1) := by
  exact B3OriginalRestrictionDataR49.original_restriction_data
    (originalComponentSource iota sigma F s M J hJ hminus lineEquiv hline
      norm hnorm hclass nw hnw hswap hodd) i spin rho delta hocc hform

set_option pp.maxSteps 20000 in
#check originalComponentSource
set_option pp.maxSteps 20000 in
#check original_family_restriction_data
end Feit.B3OriginalJordanComponentR49
