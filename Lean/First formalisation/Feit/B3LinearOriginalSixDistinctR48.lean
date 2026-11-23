import Feit.B3LinearOriginalSpectralDistinctR48
import Feit.B3LinearOriginalProjectorR46

/-! The three original signed B3 blocks give six distinct actual characters.
Cross-shape equality is excluded by C squared having the three distinct
values 1,q^3,q^6; within each shape the already proved sign distinction is
used. The original twelve HL words also derive centrality of C on the WHOLE
commutant, without a single-factor dictionary on that whole space.
No full six-character injectivity or census is an input. The original
family must still bind each literal projector and its Murphy-square value. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSixDistinctR48
open Representation B3LinearCrossedOperatorsR46 B3LinearOriginalProjectorR46

section WholeWords
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem original_corrected_central (a b j : Aˣ)
    (hbraid : a*b*a=b*a*b) (hja : j*a=b*j) (hjb : j*b=a*j)
    (hHL : ∀ x : A, ∃ u v : Fin 6 → ℂ,
      x=(∑ k, u k • word (a : A) (b : A) k)+
        (∑ k, v k • word (a : A) (b : A) k)*(j : A)) (x : A) :
    Commute ((corrected a b j : Aˣ) : A) x := by
  have hJ : Commute (corrected a b j) j :=
    (j_commutes_longest a b j hbraid hja hjb).symm.inv_left.mul_left (Commute.refl j)
  have hJ' : Commute ((corrected a b j : Aˣ) : A) (j : A) :=
    congrArg (fun z : Aˣ => (z : A)) hJ.eq
  have hsum (u : Fin 6 → ℂ) : Commute ((corrected a b j : Aˣ) : A)
      (∑ k, u k • word (a : A) (b : A) k) :=
    Commute.sum_right Finset.univ _ _ (fun k _ =>
      (corrected_commutes_word a b j hbraid hja hjb k).smul_right (u k))
  obtain ⟨u,v,rfl⟩ := hHL x
  exact (hsum u).add_right ((hsum v).mul_right hJ')
end WholeWords

theorem residual_values_injective (q : ℝ) (hq : 1 < q) :
    Function.Injective (fun i : Fin 3 => ((q : ℂ)^residualExponent i)) := by
  intro i j hij
  change (q : ℂ)^residualExponent i=(q : ℂ)^residualExponent j at hij
  have hpow : q^residualExponent i=q^residualExponent j := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow] using hij
  have he := (pow_right_strictMono₀ hq).injective hpow
  fin_cases i <;> fin_cases j <;>
    first | rfl | (norm_num [residualExponent,B3LinearA2FullTwistR46.exponent] at he)

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (rho : Representation ℂ G V)
  (e : Fin 3 × Bool → IntertwiningMap rho rho)
  (he : ∀ l, IsIdempotentElem (e l))
  (z : IntertwiningMap rho rho) (hz : ∀ x : IntertwiningMap rho rho, Commute z x)
  (q : ℝ) (hq : 1 < q)
  (hvalues : ∀ l, z*e l=((q : ℂ)^residualExponent l.1) • e l)
  (hirr : ∀ l, IsIrreducible (e l).range.toRepresentation)
  (chars : Fin 3 × Bool → Irr G)
  (hchars : ∀ l, (chars l : G → ℂ)=(e l).range.toRepresentation.character)
  (hsign : ∀ i : Fin 3, chars (i,true)≠chars (i,false))

include he hz hq hvalues hirr hchars hsign in
theorem original_six_injective : Function.Injective chars := by
  rintro ⟨i,s⟩ ⟨j,t⟩ hij
  have hshape : i=j := by
    by_contra hn
    have hs := (residual_values_injective q hq).ne hn
    letI := hirr (i,s)
    letI := hirr (j,t)
    apply B3LinearOriginalSpectralDistinctR48.original_spectral_characters_distinct
      rho (e (i,s)) (e (j,t)) z (he (i,s)) (he (j,t))
      _ _ hs hz (hvalues (i,s)) (hvalues (j,t))
    exact (hchars (i,s)).symm.trans ((congrArg (fun x : Irr G => (x : G → ℂ)) hij).trans (hchars (j,t)))
  subst j
  have hbool : s=t := by
    cases s <;> cases t
    · rfl
    · exact False.elim (hsign i hij.symm)
    · exact False.elim (hsign i hij)
    · rfl
  exact congrArg (fun b => (i,b)) hbool

include he hz hq hvalues hirr hchars hsign in
theorem original_six_image_card : Nat.card (Set.range chars)=6 := by
  rw [Nat.card_range_of_injective
    (original_six_injective rho e he z hz q hq hvalues hirr chars hchars hsign)]
  simp

end Feit.B3LinearOriginalSixDistinctR48
