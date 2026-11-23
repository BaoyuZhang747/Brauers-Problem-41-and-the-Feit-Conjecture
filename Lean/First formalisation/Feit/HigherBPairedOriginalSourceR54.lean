import Feit.HigherBPairedOriginalUpperR54
import Feit.HigherBPairedFullActorR54

/-! Original higher-B paired source composition. The upper character and
its two field bounds are constructed first, then the exact same X enters
the retained odd/even full-stabilizer pair. No upper character, field-bound
outcome, matched pair or family source conclusion is a public input.
Actual root, torus, regular-embedding, series and actor interpretations
remain internal conditional data; no all-character population is claimed. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBPairedOriginalSourceR54
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7RationalSeriesBasicSetR44
open E7DiagonalPairOriginalUpperR44 (embedded)
open scoped MatrixGroups

variable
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
      CEBasis (normal phi) (residue ell hell) Fbasis (series s))

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharP F p]
  (iota : SL(3, F) × SL(2, F) →* (normal phi))
  (basis : Module.Basis (Fin 2) F K) (hiota : Function.Injective iota)
  (hneg : (-1 : F) ≠ 1)
  (hcenter : ∀ z : Subgroup.center (normal phi),
    (z : (normal phi)) = 1 ∨
    (z : (normal phi)) = iota (1, E6CyclicSubgroupR38.diagonalHom (-1)))
  (hZ : Nat.card (Subgroup.center (normal phi)) = 2)
  (hnoncomm : ¬ IsMulCommutative (normal phi))
  (houter : ∀ q : Subgroup.zpowers phi,
    q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
  (hprime : ∀ x, phi ((normalEquiv phi).symm (iota x)) =
    (normalEquiv phi).symm (iota x))
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
  (d8 : Kˣ) (hd8 : orderOf d8 = 8) (hodd : Odd p)

include hm horder hfield hbeta hdualN hne hrestriction htwist hM hA
  hNormal hMiddle hparameterOrder hparameterDiv hd4 hzeta hocc hSFT
  hpartition hperm hp hpublished hCE basis hiota hneg hcenter hZ
  hnoncomm houter hprime hform hd8 hodd in
/-- The a=0 branch constructs its upper character before the odd-field pair. -/
theorem original_odd_source (ha : a = 0) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      ∃ Q : CyclotomicMatchedPairRealization N rho
          (characterStabilizer (Irr.ofOrdinary rho)),
        Q.pair.alpha.field = cyclotomicField (8 * p) ∧
        Q.pair.upperDimension = X.val.realization.degree ∧
        HEq Q.pair.upper (hA.realise X.val.realization).representation ∧
        Q.pair.lowerDimension = 1 ∧
        (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
          X (b : Ambient phi) ∈ rho.field) ∧
        X.val.field ≤ cyclotomicField (8 * 2 ^ a * p) ∧
        (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
          X (b : Ambient phi) ∈ cyclotomicField (8 * p)) ∧
        X.val.conductor ∣ 8 * 2 ^ a * p := by
  subst a
  obtain ⟨X, hmiddle, hX, hvalues, hconductor⟩ :=
    HigherBPairedOriginalUpperR54.exists_original_upper
      phi delta rho 0 m hm horder hfield beta hbeta hdualN hne
      M spin Theta hrestriction htwist hM hA hNormal hMiddle
      series s d hparameterOrder hparameterDiv hd4 zeta hzeta hocc
      hSFT hpartition perm hperm Fbasis p hp residue hpublished hCE
  have horder0 : orderOf phi = m := by simpa using horder
  have hX0 : X.val.field ≤ cyclotomicField (8 * p) := by simpa using hX
  obtain ⟨Q, hf, hr, hR, hl⟩ :=
    HigherBPairedFullActorR54.original_odd_realization
      (phi := phi) (iota := iota) (basis := basis) (hiota := hiota)
      (hneg := hneg) (hcenter := hcenter) (hZ := hZ) (hnoncomm := hnoncomm)
      (houter := houter) (hprime := hprime) (delta := delta) (hform := hform)
      (rho := rho) (hdiagonal := hne) (X := X) (hBrauer := hA)
      (d := d8) (hd := hd8) (p := p) (hp := hp) (hodd := hodd)
      m horder0 hX0
  exact ⟨X, Q, hf, hr, hR, hl, hmiddle, hX, hvalues, hconductor⟩

variable {E : Type} [Field E] [Algebra K E] [Finite E]

include hm horder hfield hbeta hdualN hne hrestriction htwist hM hA
  hNormal hMiddle hparameterOrder hparameterDiv hd4 hzeta hocc hSFT
  hpartition hperm hp hpublished hCE basis hiota hneg hcenter hZ
  hnoncomm houter hprime hform hd8 hodd in
/-- The finite-field torus branch uses the same freshly constructed X. -/
theorem original_even_source
    (hcard : Nat.card K = p ^ 2)
    (hperiod : SwappedFiniteFieldCarrier.period K E = 2 ^ a * m)
    (tau : Eˣ × Eˣ →* (Ambient phi))
    (hTd : ∀ t : Kˣ, tau (SwappedFiniteFieldCarrier.basePair K E p t) =
      ((iota (E7DiagonalPrimeLeviR44.normCorrected basis t, 1) : normal phi) : Ambient phi))
    (hF : ∀ t, generatorElement phi * tau t =
      tau (SwappedFiniteFieldNorm.action p t) * generatorElement phi)
    (hTN : ∀ t, tau t ∈ normal phi)
    (hTU : ∀ t (u : Multiplicative F), Commute (tau t)
      ((iota (1, SL2BruhatCoordinatesR19.upperHom u) : normal phi) : Ambient phi)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      ∃ Q : CyclotomicMatchedPairRealization N rho
          (characterStabilizer (Irr.ofOrdinary rho)),
        Q.pair.alpha.field = cyclotomicField (8 * p) ∧
        Q.pair.upperDimension = X.val.realization.degree ∧
        HEq Q.pair.upper (hA.realise X.val.realization).representation ∧
        Q.pair.lowerDimension = 1 ∧
        (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
          X (b : Ambient phi) ∈ rho.field) ∧
        X.val.field ≤ cyclotomicField (8 * 2 ^ a * p) ∧
        (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
          X (b : Ambient phi) ∈ cyclotomicField (8 * p)) ∧
        X.val.conductor ∣ 8 * 2 ^ a * p := by
  obtain ⟨X, hmiddle, hX, hvalues, hconductor⟩ :=
    HigherBPairedOriginalUpperR54.exists_original_upper
      phi delta rho a m hm horder hfield beta hbeta hdualN hne
      M spin Theta hrestriction htwist hM hA hNormal hMiddle
      series s d hparameterOrder hparameterDiv hd4 zeta hzeta hocc
      hSFT hpartition perm hperm Fbasis p hp residue hpublished hCE
  obtain ⟨Q, hf, hr, hR, hl⟩ :=
    HigherBPairedFullActorR54.original_even_realization
      (phi := phi) (iota := iota) (basis := basis) (hiota := hiota)
      (hneg := hneg) (hcenter := hcenter) (hZ := hZ) (hnoncomm := hnoncomm)
      (houter := houter) (hprime := hprime) (delta := delta) (hform := hform)
      (rho := rho) (hdiagonal := hne) (X := X) (hBrauer := hA)
      (d := d8) (hd := hd8) (p := p) (hp := hp) (hodd := hodd)
      hcard a m horder hperiod tau hTd hF hTN hTU hX hvalues
  exact ⟨X, Q, hf, hr, hR, hl, hmiddle, hX, hvalues, hconductor⟩

end Feit.HigherBPairedOriginalSourceR54
