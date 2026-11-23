import Feit.OrdinarySplittingLines
import Feit.SimpleClassInertia

/-! The single-prime contradiction in the inertia detector. Actual ordinary
returns at a genuine prime imply splitting-residue weight invariance. A
conjugation-fixed normal class forces a complementary Sylow subgroup into
its actual inertia. Prime-to-residue reduction preserves the nontrivial
return line there, and actual cyclic Clifford multiplicities force the
normal coefficient to be divisible by p. No weight invariance, freeness,
coefficient formula or detector conclusion is supplied as a premise. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation

open NumberField NumberFieldModularSystem SimpleRepresentationClasses

variable {G H Q : Type} [Group G] [Finite G] [Group H] [Finite H]
  [Group Q] [Finite Q] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)
  (P : Ideal (𝓞 R.field)) [P.IsPrime]
  {ℓ p : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})] [Fact p.Prime]
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]

theorem no_prime_inertia_return_of_fixed_coefficient
    (hℓ : ℓ.Prime) (hpℓ : ¬ ℓ ∣ p)
    (h : BrauerRealisationInput G)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (ι : H →* G) (S : Sylow p H) (c : Class E N)
    (hfixed : ∀ g : S, automorphism (MulAut.conjNormal (ι g)) c = c)
    (hcoef : ¬ p ∣ ModularCoefficientHom.coefficient N (SimpleRepresentationClasses.representation E N c)
      (L.splittingReduction (residueField R.field P) E))
    (ν : Q →* (G →* ℂˣ)) (hcard : Nat.card Q = p)
    (hKill : ∀ (a : Q) (n : N), ν a n = 1)
    (horder : ∃ a : Q, orderOf ((ν a).comp ι) = p)
    (σ : Q → (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hreturn : ∀ a, Irr.galoisConjugate h (σ a) X = X.twist (ν a))
    (hinertia : ∀ a,
      R.coefficientRestriction (σ a) ∈ P.inertia (R.field ≃ₐ[ℚ] R.field)) : False := by
  let μ : Q →* (G →* Eˣ) := (R.splittingLineHom P E).comp ν
  have hμKill : ∀ (a : Q) (n : N), μ a n = 1 := by
    intro a n
    exact R.splittingLineHom_value_one P E (ν a) n (hKill a n)
  have hpow (a : Q) : ν a ^ p = 1 := by
    have ha : a ^ p = 1 := by rw [← hcard]; exact pow_card_eq_one'
    exact (map_pow ν a p).symm.trans ((congrArg ν ha).trans (map_one ν))
  have hnontrivial : ∃ a : Q,
      (μ a).comp (NormalRepresentationInertia.inertia N (SimpleRepresentationClasses.representation E N c)).subtype ≠ 1 := by
    obtain ⟨a, ha⟩ := horder
    refine ⟨a, line_nontrivial_on_inertia_of_fixed_sylow N ι (μ a) ?_ S c hfixed⟩
    exact (R.splittingLine_comp_orderOf P E hℓ hpℓ (ν a) (hpow a) ι).trans ha
  apply hcoef
  apply prime_dvd_normal_coefficient N (SimpleRepresentationClasses.representation E N c)
    (L.splittingReduction (residueField R.field P) E) μ hμKill p hcard hnontrivial
  intro a d
  exact R.splittingCompositionWeight_of_ordinary_inertia_return P E hℓ h hL L
    (σ a) (ν a) (hreturn a) (hinertia a) d.val

end Feit.FiniteCyclotomicRealisation
