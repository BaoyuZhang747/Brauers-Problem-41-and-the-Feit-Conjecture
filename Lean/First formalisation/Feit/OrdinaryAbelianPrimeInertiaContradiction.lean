import Feit.OrdinarySplittingLines
import Feit.AbelianExtensionRestrictionCoefficient
import Feit.ModularOddCoefficientExtension

/-! The noncyclic abelian-quotient inertia contradiction for the same actual
ordinary character X. Genuine ordinary inertia returns supply stable-lattice
weight invariance. Actual Gallagher restriction gives coefficient one and a
free quotient-line action. For an abelian 2-group quotient, an odd coefficient
itself supplies the extension; extension existence is not an input to that
endpoint. The precise published Brauer and lattice-independence inputs remain
explicit. -/

noncomputable section
namespace Feit.FiniteCyclotomicRealisation

open NumberField NumberFieldModularSystem SimpleRepresentationClasses

variable {G Q W : Type} [Group G] [Finite G] [Group Q] [Finite Q] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)
  (P : Ideal (𝓞 R.field)) [P.IsPrime]
  {ℓ p : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

theorem no_prime_inertia_return_of_abelian_extension [Fact p.Prime]
    (hℓ : ℓ.Prime) (hpℓ : ¬ ℓ ∣ p)
    (h : BrauerRealisationInput G)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (Φ : Representation E N W) [Representation.IsIrreducible Φ]
    (π : Representation E G W) (hπ : π.comp N.subtype = Φ)
    (hcoef : ¬ p ∣ ModularCoefficientHom.coefficient N Φ
      (L.splittingReduction (residueField R.field P) E))
    (ν : Q →* (G →* ℂˣ)) (hcard : Nat.card Q = p)
    (hKill : ∀ (a : Q) (n : N), ν a n = 1)
    (horder : ∃ a : Q, orderOf (ν a) = p)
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
  have hnontrivial : ∃ a : Q, μ a ≠ 1 := by
    obtain ⟨a, ha⟩ := horder
    have hr : orderOf (μ a) = p := by
      have hr := R.splittingLine_comp_orderOf P E hℓ hpℓ (ν a) (hpow a) (MonoidHom.id G)
      simpa only [μ, MonoidHom.comp_apply, MonoidHom.comp_id] using hr.trans ha
    refine ⟨a, fun hz => ?_⟩
    rw [hz, orderOf_one] at hr
    exact (Fact.out : p.Prime).ne_one hr.symm
  apply hcoef
  apply prime_dvd_normal_coefficient_of_abelian_extension N Φ π hπ
    (L.splittingReduction (residueField R.field P) E) μ hμKill p hcard hnontrivial
  intro a d
  exact R.splittingCompositionWeight_of_ordinary_inertia_return P E hℓ h hL L
    (σ a) (ν a) (hreturn a) (hinertia a) d.val

/-- The abelian-two endpoint derives the actual extension from the odd normal
coefficient before applying the prime-return contradiction. -/
theorem no_two_inertia_return_of_odd_coefficient
    (hℓ : ℓ.Prime) (hℓtwo : ¬ ℓ ∣ 2)
    (h : BrauerRealisationInput G)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hℓ))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (Φ : Representation E N W) [Representation.IsIrreducible Φ]
    (hinv : ∀ g : G, Nonempty (Representation.Equiv Φ
      (Φ.comp (conjugationAction N g).toMonoidHom)))
    (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar E ≠ 2)
    (hodd : Odd (ModularCoefficientHom.coefficient N Φ
      (L.splittingReduction (residueField R.field P) E)))
    (ν : Q →* (G →* ℂˣ)) (hcard : Nat.card Q = 2)
    (hKill : ∀ (a : Q) (n : N), ν a n = 1)
    (horder : ∃ a : Q, orderOf (ν a) = 2)
    (σ : Q → (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hreturn : ∀ a, Irr.galoisConjugate h (σ a) X = X.twist (ν a))
    (hinertia : ∀ a,
      R.coefficientRestriction (σ a) ∈ P.inertia (R.field ≃ₐ[ℚ] R.field)) : False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨π, hπ⟩ := ModularOddCoefficientExtension.exists_extension N Φ
    (L.splittingReduction (residueField R.field P) E) hinv hQ hchar hodd
  apply R.no_prime_inertia_return_of_abelian_extension P E hℓ hℓtwo h hL L N Φ π hπ
    ?_ ν hcard hKill horder σ hreturn hinertia
  exact fun hd => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)

end Feit.FiniteCyclotomicRealisation
