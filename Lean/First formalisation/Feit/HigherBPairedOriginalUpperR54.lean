import Feit.E7DiagonalPairOriginalUpperR44
import Feit.B3OriginalPairedQuadraticR44

/-! Select one original higher-B paired upper character from the actual
regular-embedding pair, commuting odd-middle duality and rational-series
basic sets. The quadratic degree, unramifiedness, middle extension, global
extension and both upper field bounds are derived, not input fields.
Actual root/diagonal/series interpretation remains explicit internal data. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBPairedOriginalUpperR54
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field embedded_invariant)

theorem exists_original_upper
    {N : Type} [Group N] [Fintype N]
    (phi delta : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    (hfield : ∀ n, rho.character (phi n) = rho.character n)
    (beta : MulAut N) (hbeta : Commute beta (phi ^ (2 ^ a)))
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (hne : ¬ ∀ n, rho.character (delta n) = rho.character n)
    {H : Type*} [Group H] [Finite H] (M : Subgroup H) [M.Normal]
    (spin : N ≃* M) (Theta : Irr H)
    (hrestriction : ∀ n : M, Theta (n : H) =
      rho.character (spin.symm n) + rho.character (delta (spin.symm n)))
    (htwist : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
        (sigma (Theta.closureValue x) : ℂ) =
          (nu (QuotientGroup.mk' M x) : ℂ) * Theta x)
    (hM : BrauerRealisationInput M)
    (hA : BrauerRealisationInput (Ambient phi))
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {D : Type} [Group D] (series : D → Set (Irr (normal phi))) (s : D)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi)) (hd4 : d ∣ 4)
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
    (p : ℕ) (hp : p.Prime)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a), X (b : Ambient phi) ∈ rho.field) ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * p) ∧
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
        X (b : Ambient phi) ∈ cyclotomicField (8 * p)) ∧
      X.val.conductor ∣ 8 * 2 ^ a * p := by
  have hinv := embedded_invariant phi rho hfield
  have hquad : Module.finrank ℚ (embedded phi rho).field ≤ 2 := by
    rw [embedded_field]
    exact B3OriginalPairedQuadraticR44.finrank_le_two
      rho delta M spin hne Theta hrestriction htwist hM
  let j := B3OddMiddleDualityR44.automorphism phi (2 ^ a) beta hbeta
  have hj := B3OddMiddleDualityR44.normal_map phi (2 ^ a) beta hbeta
  have hdual := B3OddMiddleDualityR44.duality_on_normal phi (2 ^ a) beta hbeta rho hdualN
  have hquot := B3OddMiddleDualityR44.quotient_fixed phi (2 ^ a) beta hbeta
  have hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ p →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 (embedded phi rho).field) = 1 := by
    intro ell hell htwo hnp
    letI : Fact ell.Prime := ⟨hell⟩
    have hcop : ell.Coprime d := (hell.coprime_iff_not_dvd).mpr (by
      intro hld
      have hpow : ell ∣ 2 ^ 2 := by simpa using dvd_trans hld hd4
      have htwoD : ell ∣ 2 := hell.dvd_of_dvd_pow hpow
      rcases (Nat.dvd_prime Nat.prime_two).mp htwoD with he | he
      · exact hell.ne_one he
      · exact htwo he)
    exact RationalSeriesInertiaUnramifiedR44.unramified_from_original_series
      ell series s d hparameterOrder hparameterDiv zeta hzeta hcop hNormal hSFT
      ((hCE ell hell htwo hnp).1.comp (fun c : series s => ULift.up c)
        (fun _ _ h => congrArg ULift.down h)) hocc
  have hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (SourceCyclicConductorR2.BlockBasisAt (normal phi)
        (complement (generatorElement phi) m) (embedded phi rho) ell (residue ell hell)) := by
    intro ell hell htwo hnp
    letI : Fact ell.Prime := ⟨hell⟩
    exact ⟨blockBasisAt (normal phi) series hpartition perm hperm s (embedded phi rho) hocc
      (residue ell hell) Fbasis (complement (generatorElement phi) m) hinv
      (hpublished ell hell htwo hnp).1 (hCE ell hell htwo hnp)⟩
  obtain ⟨X, hmiddle, _, hX, hvalues, hconductor⟩ :=
    B3PairedUpperR44.exists_same_upper (normal phi) (generatorElement phi)
      (B3FaithfulSemidirectR44.complement phi) a m
      ((B3FaithfulSemidirectR44.generator_order phi).trans horder) hm
      (embedded phi rho) hA hNormal hMiddle hinv j hj hdual hquot hquad
      p hp.pos hbase residue hpublished hsets
  rw [embedded_field] at hmiddle
  exact ⟨X, hmiddle, hX, hvalues, hconductor⟩

end Feit.HigherBPairedOriginalUpperR54
