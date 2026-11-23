import Feit.E6FaithfulEvenUpperR54
import Feit.E6ZeroNeutralCEApplicationR56

/-! Original ZERO Step7 oriented labels 012/021. On the actual cyclic actor,
the same cubic-field rho and commuting graph duality feed the retained paired
upper construction. The literal neutral cocharacter, same rational series and
actual coefficient/block dictionary derive its CE input. Labels are rational
conjugacy classes; parameter powers pass through classOf, never an injective
partition on dual-group elements. One X carries the
odd-middle field, whole bound and conductor simultaneously. No upper extension,
CE basis or conductor conclusion is supplied. Actual character/actor/series
and geometric population remain internal; this is not a whole-family claim. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedNeutralUpperR57
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field embedded_invariant)

/-- Same oriented rho, same neutral parameter and one selected extension.
The source applicability retains actual field/graph action and normal-group
identification. kappa=1 in characteristic two and kappa=p otherwise; the
cocharacter at index zero is the literal original omega-four lift. -/
theorem from_original_neutral_series
    {N : Type} [Group N] [Fintype N]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    (hfield : rho.field = cyclotomicField 3)
    (hinvariant : ∀ n, rho.character (phi n) = rho.character n)
    (beta : MulAut N) (hbeta : Commute beta (phi ^ (2 ^ a)))
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (hA : BrauerRealisationInput (Ambient phi))
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {G U Label : Type} [Group G] [Group U]
    (series : Label → Set (Irr (normal phi))) (label : Label)
    (classOf : G → Label) (parameter : Label → G) (s : G)
    (hlabel : classOf s = label) (hparameter : parameter label = s)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : embedded phi rho ∈ series label)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series label, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (classOf (s ^ k)))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → Label → Label)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (kappa : ℕ) (hkappa : 0 < kappa)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * kappa →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (Fdual : G →* G) (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 : U) (h3 : zeta3 ^ 3 = 1)
    (b z : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 1 0) * z)
    (hsemisimple : semisimple s) (hfixed : Fdual s = s)
    (p componentOrder : ℕ) (hchar : p = 2 ∨ p = kappa)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr (normal phi), ∃ n : ℕ,
      ∃ R : Representation Fbasis (normal phi) (Fin n → Fbasis),
        ∀ x, (R.character x : ℂ) = psi x)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field (normal phi)))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks
        (residue ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr (normal phi), ∃ n : ℕ,
        ∃ R : Representation Fbasis (normal phi) (Fin n → Fbasis),
          ∀ x, (R.character x : ℂ) = psi x) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ p →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) =>
          fun n : PrimeRegularElement (G := normal phi) ell => selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift (normal phi))
          (CEblocks ell hell t) => psi.val.val)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a), X (b : Ambient phi) ∈ rho.field) ∧
      (CharacterExtensions.restriction (normal phi) (embedded phi rho)
        (B3OddMiddleDualityR44.middle phi (2 ^ a)) le_sup_left X).val.field = rho.field ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * (3 * kappa)) ∧
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
        X (b : Ambient phi) ∈ cyclotomicField (8 * (3 * kappa))) ∧
      X.val.conductor ∣ 8 * 2 ^ a * (3 * kappa) := by
  have hd6 : d ∣ 6 := by
    rw [← hparameterOrder]
    exact (same_parameter_order_and_prime_to evaluate zeta3 1 h3 (by simp) 0
      b z s hz hz3 hs).1
  have hCEbase := E6ZeroNeutralCEApplicationR56.basis_from_original_parameter
    series label parameter Fdual semisimple Good hgoodE6
    evaluate zeta3 1 h3 (by simp) 0 b z s hz hz3 hs hparameter hsemisimple hfixed
    p kappa componentOrder hchar hcomponent Fbasis residue hmodels CEblocks hblocks hCEpublished
  have hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * kappa →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series label) := by
    intro ell hell htwo hnr
    exact hCEbase ell hell htwo hnr
  have hoccPower : embedded phi rho ∈ series (classOf s) := by
    simpa only [hlabel] using hocc
  have hSFTPower : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ (fun t : G => series (classOf t)) s, ∃ k : ℕ,
        gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ (fun t : G => series (classOf t)) (s ^ k) := by
    intro gamma chi hchi
    exact hSFT gamma chi (by simpa only [hlabel] using hchi)
  have hCEpower : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * kappa →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series (classOf s)) := by
    intro ell hell htwo hnr
    simpa only [hlabel] using hCE ell hell htwo hnr
  have hinv := embedded_invariant phi rho hinvariant
  have hquad : Module.finrank ℚ (embedded phi rho).field ≤ 2 := by
    rw [embedded_field,hfield,cyclotomicField_finrank,
      Nat.totient_prime Nat.prime_three]
  let j := B3OddMiddleDualityR44.automorphism phi (2 ^ a) beta hbeta
  have hj := B3OddMiddleDualityR44.normal_map phi (2 ^ a) beta hbeta
  have hdual := B3OddMiddleDualityR44.duality_on_normal phi (2 ^ a) beta hbeta rho hdualN
  have hquot := B3OddMiddleDualityR44.quotient_fixed phi (2 ^ a) beta hbeta
  have hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ 3 * kappa →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 (embedded phi rho).field) = 1 := by
    intro ell hell htwo hnr
    letI : Fact ell.Prime := ⟨hell⟩
    have hcop : ell.Coprime d := (hell.coprime_iff_not_dvd).mpr (by
      intro hld
      have hld6 : ell ∣ 2 * 3 := dvd_trans hld hd6
      rcases hell.dvd_mul.mp hld6 with h2 | h3
      · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with he | he
        · exact hell.ne_one he
        · exact htwo he
      · rcases (Nat.dvd_prime Nat.prime_three).mp h3 with he | he
        · exact hell.ne_one he
        · apply hnr
          rw [he]
          exact dvd_mul_right 3 kappa)
    exact RationalSeriesInertiaUnramifiedR44.unramified_from_original_series
      ell (fun t : G => series (classOf t)) s d hparameterOrder hparameterDiv zeta hzeta hcop hNormal hSFTPower
      ((hCEpower ell hell htwo hnr).1.comp (fun c : series (classOf s) => ULift.up c)
        (fun _ _ h => congrArg ULift.down h)) hoccPower
  have hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * kappa →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (SourceCyclicConductorR2.BlockBasisAt (normal phi)
        (complement (generatorElement phi) m) (embedded phi rho) ell (residue ell hell)) := by
    intro ell hell htwo hnr
    letI : Fact ell.Prime := ⟨hell⟩
    exact ⟨blockBasisAt (normal phi) series hpartition perm hperm label (embedded phi rho) hocc
      (residue ell hell) Fbasis (complement (generatorElement phi) m) hinv
      (hpublished ell hell htwo hnr).1 (hCE ell hell htwo hnr)⟩
  obtain ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor⟩ :=
    B3PairedUpperR44.exists_same_upper (normal phi) (generatorElement phi)
      (B3FaithfulSemidirectR44.complement phi) a m
      ((B3FaithfulSemidirectR44.generator_order phi).trans horder) hm
      (embedded phi rho) hA hNormal hMiddle hinv j hj hdual hquot hquad
      (3 * kappa) (Nat.mul_pos (by decide) hkappa) hbase residue hpublished hsets
  rw [embedded_field] at hmiddle hrestriction
  exact ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor⟩

end Feit.E6ZeroOrientedNeutralUpperR57
