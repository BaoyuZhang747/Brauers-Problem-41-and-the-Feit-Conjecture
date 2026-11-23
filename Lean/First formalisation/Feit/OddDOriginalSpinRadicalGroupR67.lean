import Feit.OddDOriginalSpinRadicalThetaR58
import Feit.CentralSimplePSubgroupNormalizerR2

/-! The original finite-centre and radical group deductions at an independent
carrier universe. This is the exact retained R58 group fragment; the actual
root/Gram/F and Carter3.6.8 original-model input remain unchanged.
The Type0 character-stabilizer export is deliberately separate and is still
used only on the original Type0 N by the caller. No new model inhabitant,
p-group, noncentrality, properness or character outcome is an input. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalSpinRadicalGroupR67
open CenteredJordanSumR2 OddDOriginalOrthogonalOddChainsR58
open OddDOriginalSpinRadicalThetaR58

variable {Gbar : Type*} [Group Gbar]

/-- Carter3.6.8 at the designated actual Spin/F model. This is a precise
background input, with no arbitrary-model inhabitant. -/
def OriginalFiniteCentreInput (p : ℕ) (sigma : Gbar →* Gbar) : Prop :=
  Nat.Coprime p (Nat.card (Subgroup.center (fixedSpin sigma)))

variable {S F K : Type*} [Fintype S] [DecidableEq S]
  [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  (lengths : S → ℕ) (a : S → F)
  (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
  (sigma : Gbar →* Gbar) (Pbar Ubar : Subgroup Gbar)
  (piK : Gbar →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin sigma →* (ChainMatrix (F := F) lengths)ˣ)
  (r : ℕ) (x : Fin r → K → Gbar)
  (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ) (c : Fin r → K)
  (h : OriginalRootInput lengths a ha hodd sigma Pbar Ubar piK piF r x y c)
  (p : ℕ) [Fact p.Prime] [CharP F p]

include h in
/-- The p-group property belongs to the original rational radical itself. -/
theorem originalU_isPGroup : IsPGroup p (originalU sigma Ubar) :=
  (positiveOrthogonal_isPGroup lengths a p ha hodd).of_injective
    (radicalMap lengths a ha hodd sigma Pbar Ubar piK piF r x y c h)
    (radicalMap_bijective lengths a ha hodd sigma Pbar Ubar piK piF r x y c h).1

include hodd in
private theorem original_long_chain (n : ℕ) (hn : 5 ≤ n)
    (hdim : ∑ s, lengths s = 2 * n)
    (hmult : ∀ d, (Finset.univ.filter (fun s => lengths s = d)).card ≤ 2) :
    ∃ s, 2 ≤ lengths s := by
  classical
  by_contra hlong
  have hone : ∀ s, lengths s = 1 := by
    intro s
    have hsmall : ¬2 ≤ lengths s := fun hs => hlong ⟨s, hs⟩
    obtain ⟨k, hk⟩ := hodd s
    omega
  have hcard : Fintype.card S ≤ 2 := by
    simpa [hone] using hmult 1
  have hsum : ∑ s, lengths s = Fintype.card S := by simp [hone]
  omega

include h in
/-- A nonidentity original radical point cannot lie in the prime-to-p finite
centre. The nonidentity point is constructed from the original odd chains. -/
theorem originalU_noncentral (hcentre : OriginalFiniteCentreInput p sigma)
    (htwo : (2 : F) ≠ 0) (n : ℕ) (hn : 5 ≤ n)
    (hdim : ∑ s, lengths s = 2 * n)
    (hmult : ∀ d, (Finset.univ.filter (fun s => lengths s = d)).card ≤ 2) :
    ¬ originalU sigma Ubar ≤ Subgroup.center (fixedSpin sigma) := by
  obtain ⟨s, hs⟩ := original_long_chain lengths hodd n hn hdim hmult
  obtain ⟨u, hu⟩ :=
    (radicalMap_bijective lengths a ha hodd sigma Pbar Ubar piK piF r x y c h).2
      (cayleyPoint lengths a ha hodd htwo)
  have hune : u ≠ 1 := by
    intro he
    apply cayleyPoint_ne_one lengths a ha hodd htwo s hs
    rw [← hu, he, map_one]
  have hp : p ∣ orderOf (u.val : fixedSpin sigma) := by
    rw [Subgroup.orderOf_coe]
    exact (originalU_isPGroup lengths a ha hodd sigma Pbar Ubar piK piF r x y c h p).dvd_orderOf hune
  intro hcentral
  have hd : orderOf u.val ∣ Nat.card (Subgroup.center (fixedSpin sigma)) :=
    (Subgroup.center (fixedSpin sigma)).orderOf_dvd_natCard (hcentral u.property)
  exact ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp hcentre) (hp.trans hd)

end Feit.OddDOriginalSpinRadicalGroupR67
