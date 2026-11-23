import Feit.OrdinarySplittingLines

/-! The single cubic return in the original Brauer-multiplicity argument.
The finite family of all actual classes, its free twist action, and its
restriction coefficient sum are reused from CyclicRestrictionCoefficient.
Only one prescribed ordinary character and one inertia return are used.
No free-orbit, coefficient-sum, or weight-invariance premise is needed by
the ordinary endpoint. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalBrauerMultiplicityR51

open Representation SimpleRepresentationClasses

universe u
variable {K G M V : Type u} [Field K] [Group G] [Finite G]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- The stabilizer of the actual complete composition-multiplicity function. -/
def weightStabilizer (T : Representation K G M) : Subgroup (G →* Kˣ) where
  carrier := {v | ∀ c : Class K G, compositionWeight T (twist v c) = compositionWeight T c}
  one_mem' := by intro c; rw [twist_one]
  mul_mem' := by
    intro a b ha hb c
    rw [twist_mul, ha, hb]
  inv_mem' := by
    intro a ha c
    have h := ha (twist a⁻¹ c)
    have hone : a * a⁻¹ = (1 : G →* Kˣ) := by ext g; simp
    rw [← twist_mul, hone, twist_one] at h
    exact h.symm

/-- A nontrivial cubic line cannot fix actual ambient weights when the SAME
invariant normal constituent has multiplicity prime to three. -/
theorem cubic_line_trivial_of_actual_multiplicity [IsAlgClosed K]
    [AddCommGroup V] [Module K V]
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (rho : Representation K N V) [IsIrreducible rho]
    (hinv : ∀ g : G, Nonempty (Equiv rho
      (NormalRepresentationInertia.conjugate N rho g)))
    (T : Representation K G M)
    (hmult : ¬3 ∣ ModularCoefficientHom.coefficient N rho T)
    (v : G →* Kˣ) (hkill : ∀ n : N, v n = 1) (hcube : v ^ 3 = 1)
    (hweights : ∀ c : Class K G, compositionWeight T (twist v c) = compositionWeight T c) :
    v = 1 := by
  classical
  by_contra hne
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have horder : orderOf v = 3 := orderOf_eq_prime hcube hne
  have hcard : Nat.card (Subgroup.zpowers v) = 3 := (Nat.card_zpowers v).trans horder
  letI : Finite (Subgroup.zpowers v) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let lines : Subgroup.zpowers v →* (G →* Kˣ) := (Subgroup.zpowers v).subtype
  have hall : Subgroup.zpowers v ≤ weightStabilizer T :=
    Subgroup.zpowers_le.mpr hweights
  have hkillall : ∀ (a : Subgroup.zpowers v) (n : N), lines a n = 1 := by
    intro a n
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp a.property
    change a.val n = 1
    rw [← hz, MonoidHom.zpow_apply, hkill n, one_zpow]
  have hnontrivial : ∃ a : Subgroup.zpowers v,
      (lines a).comp (NormalRepresentationInertia.inertia N rho).subtype ≠ 1 := by
    refine ⟨⟨v, Subgroup.mem_zpowers v⟩, ?_⟩
    intro h
    apply hne
    apply MonoidHom.ext
    intro g
    exact congrArg (fun f : (NormalRepresentationInertia.inertia N rho) →* Kˣ =>
      f ⟨g, hinv g⟩) h
  apply hmult
  apply prime_dvd_normal_coefficient N rho T lines hkillall 3 hcard hnontrivial
  intro a c
  exact hall a.property c.val

end Feit.E8CubicOriginalBrauerMultiplicityR51

namespace Feit.FiniteCyclotomicRealisation
open NumberField NumberFieldModularSystem SimpleRepresentationClasses

variable {G V : Type} [Group G] [Finite G] {X : Irr G}
  (R : FiniteCyclotomicRealisation X.realization)
  (P : Ideal (𝓞 R.field)) [P.IsPrime]
  {ell : ℕ} [P.LiesOver (Ideal.span {(ell : ℤ)})]
  (E : Type) [Field E] [IsAlgClosed E] [Algebra (residueField R.field P) E]
  [AddCommGroup V] [Module E V]

/-- For the SAME ordinary X and one actual inertia automorphism, the cubic
return is trivial. The actual complete extension family and its coefficient
sum, as well as inertia weight fixation, are deductions from retained proofs.
The narrow lattice-independence background remains explicit. -/
theorem original_cubic_return_trivial_of_brauer_multiplicity
    (hell : ell.Prime) (hellthree : ¬ell ∣ 3)
    (h : BrauerRealisationInput G)
    (hL : LatticeIndependenceInput (systemOfLiesOver R.field P hell))
    (L : StableIntegralLattice (localRing R.field P) R.representation)
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (rho : Representation E N V) [Representation.IsIrreducible rho]
    (hinv : ∀ g : G, Nonempty (Representation.Equiv rho
      (NormalRepresentationInertia.conjugate N rho g)))
    (hmult : ¬3 ∣ ModularCoefficientHom.coefficient N rho
      (L.splittingReduction (residueField R.field P) E))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (v : G →* ℂˣ) (hkill : ∀ n : N, v n = 1) (hcube : v ^ 3 = 1)
    (hreturn : Irr.galoisConjugate h sigma X = X.twist v)
    (hinertia : R.coefficientRestriction sigma ∈ P.inertia (R.field ≃ₐ[ℚ] R.field)) :
    v = 1 := by
  let mu : G →* Eˣ := R.splittingLineHom P E v
  have hmu : mu = 1 := by
    apply E8CubicOriginalBrauerMultiplicityR51.cubic_line_trivial_of_actual_multiplicity
      N rho hinv (L.splittingReduction (residueField R.field P) E) hmult mu
    · intro n
      exact R.splittingLineHom_value_one P E v n (hkill n)
    · change (R.splittingLineHom P E v) ^ 3 = 1
      rw [← map_pow, hcube, map_one]
    · intro c
      exact R.splittingCompositionWeight_of_ordinary_inertia_return
        P E hell h hL L sigma v hreturn hinertia c
  have horder : orderOf mu = orderOf v := by
    simpa only [MonoidHom.comp_id] using
      R.splittingLine_comp_orderOf P E hell hellthree v hcube (MonoidHom.id G)
  rw [hmu, orderOf_one] at horder
  exact orderOf_eq_one_iff.mp horder.symm

end Feit.FiniteCyclotomicRealisation
