import Feit.E7DiagonalPairOriginalUpperR44

/-! Faithful E6 EF5 on the literal normal subgroup and odd middle.
The retained generic paired-upper theorem chooses one alpha and extends that
same alpha to one X. Cubic normal field gives quadratic degree; the actual
order-three-or-six rational series and its complete CE basis give the fixed
BlockBasisAt and unramifiedness. No upper X, middle alpha, field bound or
conductor outcome is supplied. Original series/duality population is internal.
For the E6 applications r is 3 or 3*p, so 8*r is 24 or 24*p. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulEvenUpperR54
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field embedded_invariant)

/-- The original fixed-character EF5 upper, retaining the same middle
restriction and both field bounds from one extension. -/
theorem exists_same_upper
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
    {D : Type} [Group D] (series : D → Set (Irr (normal phi))) (s : D)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi)) (hd6 : d ∣ 6)
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : embedded phi rho ∈ series s)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (s ^ k))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → D → D)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (r : ℕ) (hr : 0 < r) (h3r : 3 ∣ r)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a), X (b : Ambient phi) ∈ rho.field) ∧
      (CharacterExtensions.restriction (normal phi) (embedded phi rho)
        (B3OddMiddleDualityR44.middle phi (2 ^ a)) le_sup_left X).val.field = rho.field ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * r) ∧
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
        X (b : Ambient phi) ∈ cyclotomicField (8 * r)) ∧
      X.val.conductor ∣ 8 * 2 ^ a * r := by
  have hinv := embedded_invariant phi rho hinvariant
  have hquad : Module.finrank ℚ (embedded phi rho).field ≤ 2 := by
    rw [embedded_field,hfield,cyclotomicField_finrank,
      Nat.totient_prime Nat.prime_three]
  let j := B3OddMiddleDualityR44.automorphism phi (2 ^ a) beta hbeta
  have hj := B3OddMiddleDualityR44.normal_map phi (2 ^ a) beta hbeta
  have hdual := B3OddMiddleDualityR44.duality_on_normal phi (2 ^ a) beta hbeta rho hdualN
  have hquot := B3OddMiddleDualityR44.quotient_fixed phi (2 ^ a) beta hbeta
  have hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ r →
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
          exact h3r)
    exact RationalSeriesInertiaUnramifiedR44.unramified_from_original_series
      ell series s d hparameterOrder hparameterDiv zeta hzeta hcop hNormal hSFT
      ((hCE ell hell htwo hnr).1.comp (fun c : series s => ULift.up c)
        (fun _ _ h => congrArg ULift.down h)) hocc
  have hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (SourceCyclicConductorR2.BlockBasisAt (normal phi)
        (complement (generatorElement phi) m) (embedded phi rho) ell (residue ell hell)) := by
    intro ell hell htwo hnr
    letI : Fact ell.Prime := ⟨hell⟩
    exact ⟨blockBasisAt (normal phi) series hpartition perm hperm s (embedded phi rho) hocc
      (residue ell hell) Fbasis (complement (generatorElement phi) m) hinv
      (hpublished ell hell htwo hnr).1 (hCE ell hell htwo hnr)⟩
  obtain ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor⟩ :=
    B3PairedUpperR44.exists_same_upper (normal phi) (generatorElement phi)
      (B3FaithfulSemidirectR44.complement phi) a m
      ((B3FaithfulSemidirectR44.generator_order phi).trans horder) hm
      (embedded phi rho) hA hNormal hMiddle hinv j hj hdual hquot hquad
      r hr hbase residue hpublished hsets
  rw [embedded_field] at hmiddle hrestriction
  exact ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor⟩

end Feit.E6FaithfulEvenUpperR54
