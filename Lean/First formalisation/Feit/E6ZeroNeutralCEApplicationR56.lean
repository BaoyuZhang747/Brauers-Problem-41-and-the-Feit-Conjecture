import Feit.E6ZeroNeutralParameterOrderR56

/-! Original CE application for the SAME neutral parameter and complete series.
The precise universal CE integral-lattice clause stays a published input with
all its actual rational-semisimple, good-prime, characteristic and centre
conditions. The actual dictionary is not constructed here. The original
neutral cocharacter/conjugate/central cube twist derives the parameter-order
condition; the conductor exclusion derives the remaining prime conditions.
No basis, stability, upper extension or matched result is an original input.
The retained R54 selector then chooses ONE alpha and ONE X. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroNeutralCEApplicationR56
open NumberField AbelianTwoSemidirectGeometry E6ZeroNeutralParameterOrderR56
open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter

/-- Derive all arithmetic eligibility from the same neutral parameter.
Here p is the defining characteristic, while kappa=1 in characteristic two
and kappa=p in odd characteristic. componentOrder is |(Z/Z0)^F|,
not the finite rational centre and not a dual-centralizer component. -/
theorem eligible_original_primes {U G : Type*} [Group U] [Group G]
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z)
    (p kappa componentOrder : ℕ) (hchar : p = 2 ∨ p = kappa)
    (hcomponent : componentOrder ∣ 3)
    (ell : ℕ) (hell : ell.Prime) (htwo : ell ≠ 2)
    (hnr : ¬ ell ∣ 3 * kappa) :
    ell ≠ 3 ∧ ell ≠ p ∧ Nat.Coprime ell componentOrder ∧
      Nat.Coprime ell (orderOf s) := by
  have hthree : ell ≠ 3 := by
    intro he
    apply hnr
    rw [he]
    exact dvd_mul_right 3 kappa
  have hp : ell ≠ p := by
    rcases hchar with hchar | hchar
    · simpa only [hchar] using htwo
    · intro he
      apply hnr
      rw [he, hchar]
      exact dvd_mul_left kappa 3
  have hc : Nat.Coprime ell componentOrder :=
    ((Nat.coprime_primes hell Nat.prime_three).mpr hthree).of_dvd_right hcomponent
  have horder := (same_parameter_order_and_prime_to evaluate zeta3 zeta6 h3 h6 k
    b z s hz hz3 hs).2 ell hell htwo hthree
  exact ⟨hthree, hp, hc, horder⟩

/-- Apply the precise universal CE clause to this actual full series.
The supplied predicates and Frobenius must be the actual algebraic dictionary;
semisimplicity/fixedness and the whole-series identification are not inferred
from sixth power. Goodness is the separately selected E6 table clause.
The SAME Fbasis must realize every ordinary character; C.field is the retained
algebraically closed residue field. CEblocks denotes the actual published
block sum, with its support identification supplied separately as hblocks.
Neither splitting/model existence nor that dictionary equality is inferred
from the CE lattice conclusion. -/
theorem basis_from_original_parameter
    {N U G Label : Type} [Group N] [Finite N] [Group U] [Group G]
    (series : Label → Set (Irr N)) (label : Label)
    (parameter : Label → G) (Fdual : G →* G) (semisimple : G → Prop)
    (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z)
    (hparameter : parameter label = s)
    (hsemisimple : semisimple s) (hrational : Fdual s = s)
    (p kappa componentOrder : ℕ) (hchar : p = 2 ∨ p = kappa)
    (hcomponent : componentOrder ∣ 3)
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hmodels : ∀ psi : Irr N, ∃ d : ℕ,
      ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (C ell hell).field N))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (C ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr N, ∃ d : ℕ, ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ p →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := N) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((C ell hell).primeRegularRootLift N) (CEblocks ell hell t) => psi.val.val)) :
    ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * kappa →
      letI : Fact ell.Prime := ⟨hell⟩
      E6ZeroRationalUpperR54.CEBasis (C ell hell) Fbasis (series label) := by
  intro ell hell htwo hnr
  obtain ⟨hthree, hp, hc, ho⟩ := eligible_original_primes evaluate zeta3 zeta6
    h3 h6 k b z s hz hz3 hs p kappa componentOrder hchar hcomponent ell hell htwo hnr
  have hCEs := hCEpublished hmodels label
  rw [hparameter] at hCEs
  have hb := hCEs hsemisimple hrational ell hell
    (hgoodE6 ell hell htwo hthree) hp hc ho
  rw [hblocks ell hell label] at hb
  exact hb


/-- Same alpha/X selector after deriving the precise CE application inputs. -/
theorem exists_same_upper_from_neutral
    {N O P U G Label : Type} [Group N] [Group O] [Group P] [Group U] [Group G]
    [Finite N] [Finite O] [Finite P] [IsCyclic O] [IsMulCommutative P]
    (phi : O × P →* MulAut N) (rho : Irr N)
    (hExtendible : Nonempty (CharacterExtensions (normalN phi) (bottomCharacter phi rho)))
    (hO : Odd (Nat.card O)) (hP : IsPGroup 2 P)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normalN phi))
    (hL : BrauerRealisationInput (middleL phi))
    (hI : ∀ t : O × P, orderOf t = 2 → BrauerRealisationInput (involutionGroup phi t))
    (hrational : rho.field = ⊥)
    (hinv : ∀ e : O × P, ∀ n : N, rho (phi e n) = rho n)
    (series : Label → Set (Irr N)) (label : Label) (hocc : rho ∈ series label)
    (hpartition : ∀ s t (chi : Irr N), chi ∈ series s → chi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ e t chi, chi ∈ series t →
      Irr.automorphism (phi e) chi ∈ series (perm e t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (kappa : ℕ) (hkappa : 0 < kappa)
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).NavarroStableTraceInput (normalN phi))
    (parameter : Label → G) (Fdual : G →* G)
    (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (k : Fin 3)
    (b z s : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 zeta6 k) * z)
    (hparameter : parameter label = s)
    (hsemisimple : semisimple s) (hfixed : Fdual s = s)
    (p componentOrder : ℕ) (hchar : p = 2 ∨ p = kappa)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr N, ∃ d : ℕ,
      ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (C ell hell).field N))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (C ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr N, ∃ d : ℕ, ∃ R : Representation Fbasis N (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ p →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := N) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((C ell hell).primeRegularRootLift N) (CEblocks ell hell t) => psi.val.val)) :
    ∃ alpha : Irr (N ⋊[oddAction phi] O),
      (∀ x, star (alpha x) = alpha x) ∧
      ∃ halpha : ∀ n : N, alpha (SemidirectProduct.inl n) = rho n,
        (∀ beta : Irr (N ⋊[oddAction phi] O), (∀ x, star (beta x) = beta x) →
          (∀ n : N, beta (SemidirectProduct.inl n) = rho n) → beta = alpha) ∧
        ∃ X : CharacterExtensions (middleL phi) (middleCharacter phi alpha),
          X.val.field ≤ cyclotomicField (4 * Nat.card P * (3 * kappa)) ∧
          X.val.conductor ∣ 4 * Nat.card P * (3 * kappa) ∧
          ∀ t : O × P, orderOf t = 2 →
            (literalInvolutionRestriction phi rho
              (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho alpha X halpha) t).field ≤
                cyclotomicField (8 * (3 * kappa)) := by
  have hCE := basis_from_original_parameter series label parameter Fdual semisimple Good hgoodE6
    evaluate zeta3 zeta6 h3 h6 k b z s hz hz3 hs hparameter hsemisimple hfixed
    p kappa componentOrder hchar hcomponent Fbasis C hmodels CEblocks hblocks hCEpublished
  exact E6ZeroRationalUpperR54.exists_same_upper phi rho hExtendible hO hP
    hA hN hL hI hrational hinv series label hocc hpartition perm hperm Fbasis
    (3 * kappa) (Nat.mul_pos (by decide) hkappa) C hSerre hNavarro hCE

end Feit.E6ZeroNeutralCEApplicationR56
