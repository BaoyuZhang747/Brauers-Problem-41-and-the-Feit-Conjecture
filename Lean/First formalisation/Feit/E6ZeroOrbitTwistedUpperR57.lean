import Feit.E6ZeroNeutralCEApplicationR56
import Feit.E6ZeroOrbitUpperDescentR57
import Feit.E6ZeroTwistedRhoExtensionR56

/-! Original ZERO Step 5 for a length-three diagonal orbit, twisted case.
The actual C_(2f) outer coordinate supplies cyclic ordinary extendibility of
the SAME invariant rho through the retained theorem, without a CS2 premise.
Select one alpha/X by CE on N and descend precisely that X to S semidirect E.
Actual N/E/series/quotient/trace/block interpretations remain internal inputs.
Quotient coordinates do not assert that a nonpure lift has trivial power.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitTwistedUpperR57
open NumberField AbelianTwoSemidirectGeometry E6ZeroNeutralParameterOrderR56
open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter
open E6ZeroOrbitUpperDescentR57

/-- Same original rho, one alpha/X and its actual quotient upper; no extension,
field bound or descended character is supplied by the original application. -/
theorem from_original_neutral_series
    {N O P U G Label : Type} [Group N] [Group O] [Group P] [Group U] [Group G]
    [Finite N] [Finite O] [Finite P] [IsCyclic O] [IsMulCommutative P]
    (phi : O × P →* MulAut N) (rho : Irr N)
    (f : ℕ) [NeZero f]
    (coords : O × P ≃* Multiplicative (ZMod (2*f)))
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
          ((C ell hell).primeRegularRootLift N) (CEblocks ell hell t) => psi.val.val))
    {S : Type} [Group S] [Finite S]
    (psi : O × P →* MulAut S) (q : N →* S) (hq : Function.Surjective q)
    (hcompat : ∀ e, q.comp (phi e).toMonoidHom = (psi e).toMonoidHom.comp q)
    (rhoS : Irr S) (htrace : ∀ n, rhoS (q n) = rho n) :
    ∃ alpha : Irr (N ⋊[oddAction phi] O),
      (∀ x, star (alpha x) = alpha x) ∧
      ∃ halpha : ∀ n : N, alpha (SemidirectProduct.inl n) = rho n,
        (∀ beta : Irr (N ⋊[oddAction phi] O), (∀ x, star (beta x) = beta x) →
          (∀ n : N, beta (SemidirectProduct.inl n) = rho n) → beta = alpha) ∧
        ∃ X : CharacterExtensions (middleL phi) (middleCharacter phi alpha),
          X.val.field ≤ cyclotomicField (4 * Nat.card P * (3 * kappa)) ∧
          X.val.conductor ∣ 4 * Nat.card P * (3 * kappa) ∧
          ∃ Y : CharacterExtensions (normalN psi) (bottomCharacter psi rhoS),
            (∀ a, Y.val (ambientQuotient phi psi q hcompat a) = X.val a) ∧
            Y.val.field = X.val.field ∧ Y.val.conductor = X.val.conductor ∧
            Y.val.field ≤ cyclotomicField (4 * Nat.card P * (3 * kappa)) ∧
            Y.val.conductor ∣ 4 * Nat.card P * (3 * kappa) ∧
            ∀ t : O × P, orderOf t = 2 →
              characterField (fun a : involutionGroup psi t => Y.val (a : Ambient psi)) ≤
                cyclotomicField (8 * (3 * kappa)) := by
  have hExtendible := E6ZeroTwistedRhoExtensionR56.twisted_extendible phi f coords rho hinv
  obtain ⟨alpha, hreal, halpha, huniq, X, hXF, hXC, hXG⟩ :=
    E6ZeroNeutralCEApplicationR56.exists_same_upper_from_neutral phi rho
      hExtendible hO hP hA hN hL hI hrational hinv series label hocc hpartition
      perm hperm Fbasis kappa hkappa C hSerre hNavarro parameter Fdual semisimple
      Good hgoodE6 evaluate zeta3 zeta6 h3 h6 k b z s hz hz3 hs hparameter
      hsemisimple hfixed p componentOrder hchar hcomponent hmodels CEblocks hblocks hCEpublished
  let Xn := SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho alpha X halpha
  obtain ⟨Y, hvalues, hfield, hconductor, hgraph⟩ :=
    exists_same_upper_descent phi psi q hcompat hq rho rhoS htrace Xn
  refine ⟨alpha, hreal, halpha, huniq, X, hXF, hXC, Y, hvalues,
    hfield, hconductor, ?_, ?_, ?_⟩
  · exact hfield.le.trans hXF
  · rw [hconductor]
    exact hXC
  · intro t ht
    rw [hgraph t]
    have h := hXG t ht
    rw [literalInvolutionRestriction_field] at h
    have hfun : (fun a : involutionGroup phi t =>
        (CharacterExtensions.restriction (normalN phi) (bottomCharacter phi rho)
          (involutionGroup phi t) (normalN_le_involutionGroup phi t) Xn).val a) =
        (fun a : involutionGroup phi t => X.val (a : Ambient phi)) := by
      funext a
      exact CharacterExtensions.restriction_apply (normalN phi) (bottomCharacter phi rho)
        (involutionGroup phi t) (normalN_le_involutionGroup phi t) Xn a
    change characterField (fun a : involutionGroup phi t =>
      (CharacterExtensions.restriction (normalN phi) (bottomCharacter phi rho)
        (involutionGroup phi t) (normalN_le_involutionGroup phi t) Xn).val a) ≤ _ at h
    rw [hfun] at h
    exact h

end Feit.E6ZeroOrbitTwistedUpperR57
