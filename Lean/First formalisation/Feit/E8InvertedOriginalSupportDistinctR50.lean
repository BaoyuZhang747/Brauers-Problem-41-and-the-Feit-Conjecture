import Feit.E8OriginalCentralTwistR49

/-! Distinctness of the actual inverted-split cuspidal supports. The central
twist dictionary is the existing same-Levi source. Equality of two support
classes supplies a genuine normalizer conjugator; central-series covariance
and disjointness force its parameter fixed before the linear factor is
cancelled. GM's individual E6 cusp fixation and distinct cusp labels then
separate the two E6 supports. Other supports are separated by semisimple
simple-root rank, not by full torus rank (which is eight for all these Levis).
The source class quotient and standard-Levi rank dictionary remain explicit.
No HC exhaustion or target support-injectivity premise is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalSupportDistinctR50
open E8OriginalCentralTwistR49

variable {H M T : Type*} [Group H] [Group M] [Finite M]

/-- Cross-cuspidal variant of the retained fixed-lambda cancellation. -/
theorem original_cusps_not_conjugate
    (action : H →* MulAut M) (lambdaPlus rhoPlus lambdaMinus rhoMinus : Irr M)
    (D : Source (T := T) action lambdaPlus rhoPlus)
    (hmember : lambdaMinus ∈ D.series D.parameter)
    (htwist : ∀ m, lambdaMinus m = (D.epsilon D.parameter m : ℂ) * rhoMinus m)
    (hfix : ∀ n m, rhoPlus (action n m) = rhoPlus m)
    (hdistinct : rhoPlus ≠ rhoMinus) (n : H) :
    Irr.domainConjugate (action n) lambdaPlus ≠ lambdaMinus := by
  intro hconjugate
  have hm := D.covariance n D.parameter lambdaPlus D.member
  rw [hconjugate] at hm
  have hp := D.disjoint _ _ lambdaMinus hm hmember
  apply hdistinct
  apply Irr.ext
  intro m
  have he : D.epsilon D.parameter (action n m) = D.epsilon D.parameter m := by
    simpa only [hp] using (D.line_covariance n D.parameter m).symm
  have hchar : lambdaPlus (action n m) = lambdaMinus m := by
    simpa only [Irr.domainConjugate_apply] using
      congrArg (fun chi : Irr M => chi m) hconjugate
  rw [D.twist, htwist, he, hfix] at hchar
  exact mul_left_cancel₀ (Units.ne_zero _) hchar

/-- Fin8 index zero is manuscript node one. -/
def e6SupportNodes : Fin 4 → Finset (Fin 8)
  | 0 => ∅
  | 1 => {1, 2, 3, 4}
  | _ => {0, 1, 2, 3, 4, 5}

def d5SupportNodes : Bool → Finset (Fin 8)
  | false => ∅
  | true => {1, 2, 3, 4}

private theorem e6_rank_index_dichotomy (i j : Fin 4)
    (h : (e6SupportNodes i).card = (e6SupportNodes j).card) :
    i = j ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> simp_all [e6SupportNodes]

/-- The actual class map is injective without assuming its last two supports
distinct. The class-equality witness uses the SAME original E6 normalizer. -/
theorem original_e6_support_injective {C : Type*}
    (support : Fin 4 → C) (semisimpleRank : C → ℕ)
    (hrank : ∀ i, semisimpleRank (support i) = (e6SupportNodes i).card)
    (action : H →* MulAut M) (lambdaPlus rhoPlus lambdaMinus rhoMinus : Irr M)
    (D : Source (T := T) action lambdaPlus rhoPlus)
    (hmember : lambdaMinus ∈ D.series D.parameter)
    (htwist : ∀ m, lambdaMinus m = (D.epsilon D.parameter m : ℂ) * rhoMinus m)
    (hfix : ∀ n m, rhoPlus (action n m) = rhoPlus m)
    (hdistinct : rhoPlus ≠ rhoMinus)
    (hclass : support 2 = support 3 →
      ∃ n : H, Irr.domainConjugate (action n) lambdaPlus = lambdaMinus) :
    Function.Injective support := by
  have hne : support 2 ≠ support 3 := by
    intro h
    obtain ⟨n, hn⟩ := hclass h
    exact original_cusps_not_conjugate action lambdaPlus rhoPlus lambdaMinus rhoMinus
      D hmember htwist hfix hdistinct n hn
  intro i j hij
  have h := congrArg semisimpleRank hij
  rw [hrank, hrank] at h
  rcases e6_rank_index_dichotomy i j h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact (hne hij).elim
  · exact (hne hij.symm).elim

theorem original_d5_support_injective {C : Type*}
    (support : Bool → C) (semisimpleRank : C → ℕ)
    (hrank : ∀ i, semisimpleRank (support i) = (d5SupportNodes i).card) :
    Function.Injective support := by
  intro i j hij
  have h := congrArg semisimpleRank hij
  rw [hrank, hrank] at h
  cases i <;> cases j <;> simp_all [d5SupportNodes]

set_option pp.maxSteps 20000 in
#check original_cusps_not_conjugate
set_option pp.maxSteps 20000 in
#check original_e6_support_injective
#check original_d5_support_injective
end Feit.E8InvertedOriginalSupportDistinctR50
