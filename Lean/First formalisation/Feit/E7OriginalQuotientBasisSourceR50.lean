import Feit.E7OriginalQuotientRegularR50

/-! Precise per-prime data for the same original quotient series. This
record contains only the published ordinary/Brauer inflation values, series
permutation and CE integral basis upstairs. Its methods derive membership
of any character with the literal original pullback trace, then construct
the stable quotient block basis. No quotient basis, extension or hsets
outcome is a field. Original field invariance is a separate native input
to the internal method, supplied by the original character-action theorem. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OriginalQuotientBasisSourceR50
open NumberField OrdinaryCharacterAction ResidueBrauerCharacter IntegralFunctionBasis
open E7RationalSeriesBasicSetR44 SourceCyclicConductorR2 E7OriginalQuotientBasicSetR50

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] {ell : ℕ} [Fact ell.Prime]
    (C : GlobalBrauerResidueConvention ell)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (pi : G →* N) (B0 : Set (Irr G))

structure Source where
  Label : Type
  series : Label → Set (Irr N)
  partition : ∀ i j chi, chi∈series i → chi∈series j → i=j
  perm : A → Label → Label
  permuted : ∀ g t chi, chi∈series t →
    Irr.automorphism (MulAut.conjNormal g) chi∈series (perm g t)
  parameter : Label
  ordinaryInflation : Selected (series parameter) ≃ Selected B0
  ordinary_values : ∀ i g, selectedCharacter (ordinaryInflation i) g=
    selectedCharacter i (pi g)
  brauerInflation :
    ModularBlocks.brauerFunctions (K:=ℂ) (Fact.out : ell.Prime)
      (C.primeRegularRootLift N) (seriesBlocks N C F (series parameter)) ≃
    ModularBlocks.brauerFunctions (K:=ℂ) (Fact.out : ell.Prime)
      (C.primeRegularRootLift G) (sourceBlocks C F B0)
  brauer_values : ∀ psi x, (brauerInflation psi).val.val x=
    psi.val.val (primeRegularMap pi ell x)
  ce_upstairs : IsBasisOfLattice
    (fun i : Selected B0 => fun x : PrimeRegularElement (G:=G) ell =>
      selectedCharacter i x.val)
    (fun psi : ModularBlocks.brauerFunctions (K:=ℂ) (Fact.out : ell.Prime)
      (C.primeRegularRootLift G) (sourceBlocks C F B0) => psi.val.val)

namespace Source
variable (D : Source N C F pi B0) (hpi : Function.Surjective pi)

include hpi in
/-- Actual inflation identifies every character with the same pullback trace. -/
theorem mem_of_trace (chi : Irr N) (chi0 : Irr G) (hchi0 : chi0∈B0)
    (htrace : ∀ g, chi (pi g)=chi0 g) : chi∈D.series D.parameter := by
  let j : Selected B0 := ⟨⟨chi0,hchi0⟩⟩
  let i := D.ordinaryInflation.symm j
  have hi : selectedCharacter i=chi := by
    apply Irr.ext
    intro n
    obtain ⟨g,rfl⟩ := hpi n
    have hv := D.ordinary_values i g
    have he : D.ordinaryInflation i=j := D.ordinaryInflation.apply_symm_apply j
    rw [he] at hv
    exact hv.symm.trans (htrace g).symm
  rw [←hi]
  exact i.down.property

/-- The actual quotient consumer constructs the stable basis; no outcome field. -/
def blockBasisOfTrace (chi : Irr N) (chi0 : Irr G) (hchi0 : chi0∈B0)
    (htrace : ∀ g, chi (pi g)=chi0 g) (H : Subgroup A)
    (hinv : ∀ g : A, ∀ n : N, chi (MulAut.conjNormal g n)=chi n)
    (hSerre : C.SerreLatticeIndependenceInput) : BlockBasisAt N H chi ell C :=
  E7OriginalQuotientRegularR50.original_quotient_block_basis_of_surjective
    N C F pi hpi B0 (D.series D.parameter) D.ordinaryInflation D.brauerInflation
    D.ordinary_values D.brauer_values D.ce_upstairs
    D.series D.partition D.perm D.permuted D.parameter rfl chi
    (mem_of_trace N C F pi B0 D hpi chi chi0 hchi0 htrace) H hinv hSerre
end Source

set_option pp.maxSteps 20000 in
#check Source
set_option pp.maxSteps 20000 in
#check Source.mk
set_option pp.maxSteps 20000 in
#check Source.mem_of_trace
set_option pp.maxSteps 20000 in
#check Source.blockBasisOfTrace
end Feit.E7OriginalQuotientBasisSourceR50
