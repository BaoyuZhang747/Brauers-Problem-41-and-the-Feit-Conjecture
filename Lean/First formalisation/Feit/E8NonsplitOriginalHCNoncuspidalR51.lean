import Feit.E8NonsplitOriginalHCNonrealR51
import Feit.E6TwistedTwoCommonReturnR45
import Feit.E8NonsplitOriginalLeviFieldR51

/-! Noncuspidality of the actual two HC constituents uses only the universal
cuspidal orthogonality property on the SAME proper parabolic and its Levi.
No cuspidality criterion for an adjusted ambient Jordan map is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalHCNoncuspidalR51
open OrdinaryFiniteCharacterExpansionR6 E8NonsplitOriginalLeviFieldR51
open E6TwistedTwoCommonReturnR45

private theorem pairing_two_sum_ne_zero
    {G : Type} [Group G] [Fintype G] (chi psi : Irr G) :
    characterInnerProduct (chi : G → ℂ) (fun g => chi g + psi g) ≠ 0 := by
  classical
  have hadd : characterInnerProduct (chi : G → ℂ) (fun g => chi g + psi g) =
      characterInnerProduct (chi : G → ℂ) (chi : G → ℂ) +
      characterInnerProduct (chi : G → ℂ) (psi : G → ℂ) := by
    unfold characterInnerProduct
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  rw [hadd, irreducible_pairing, irreducible_pairing]
  simp only [if_pos rfl]
  split_ifs <;> norm_num

theorem original_hc_noncuspidal
    {G : Type} [Group G] [Fintype G]
    (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
    [(U.subgroupOf P).Normal] (cuspidal : Irr G → Prop)
    (hcuspidal : ∀ eta : Irr G, cuspidal eta → ∀ tau : Irr L,
      characterInnerProduct (eta : G → ℂ)
        (inducedCharacterFunction P
          (inflated P L U hLP hUP hdis hfactor tau : P → ℂ)) = 0)
    (theta : Irr L) (chi0 chi1 : Irr G)
    (hInd : inducedCharacterFunction P
      (inflated P L U hLP hUP hdis hfactor theta : P → ℂ) =
        fun g => chi0 g + chi1 g) (b : Bool) :
    ¬ cuspidal (branch chi0 chi1 b) := by
  intro hc
  have hzero := hcuspidal (branch chi0 chi1 b) hc theta
  rw [hInd] at hzero
  cases b
  · exact pairing_two_sum_ne_zero chi0 chi1 hzero
  · apply pairing_two_sum_ne_zero chi1 chi0
    simpa only [branch, if_true, add_comm] using hzero

end Feit.E8NonsplitOriginalHCNoncuspidalR51
