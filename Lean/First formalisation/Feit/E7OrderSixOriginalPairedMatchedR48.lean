import Feit.E7DiagonalPairSmoothOrderR45
import Feit.E7OrderSixOriginalFixedPairR47

/-! The original order-six fixed-component branch with its actual full actor.
The same Jordan family produces its two constituents, rational sum and
positive-field stability through the actual order-twelve lift. These deductions
feed the previously checked original Lang/carrier construction at order six.
Selected-label source projection and rational-conjugator dictionaries remain
explicit. No order-four hypothesis, pair invariance, extension, field bound or
matched-pair conclusion is assumed. The separate nine moved labels are not
covered here. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalPairedMatchedR48
open Matrix NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44
open E7RationalOriginalCoverR44 E7OriginalProductLineR38 E7OriginalTorusLiftR38
open E7D4OriginalSelectedJordanR45 EndomorphismFixedPeriodR11

variable {F L N : Type} [Field F] [Field L] [Algebra F L] [Group N] [Fintype N]
  (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)

theorem original_paired_matched
    [Finite F] [Finite L]
    {K G T0 QN : Type*} [Field K] [Group G] [CommGroup T0] [Group QN]
    (p a m : ℕ) (hp : p.Prime) (hodd : Odd p) (hp12 : p.Coprime 12) [CharP F p]
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2)
    (hker : iota.ker = MatrixSignQuotient.signs F)
    (hnoncomm : ¬ IsMulCommutative N) (hZ : Nat.card (Subgroup.center N) = 2)
    (phi : MulAut N) (inc : N →* G) (hinc : Function.Injective inc)
    (Frob : G →* G) (hphi : ∀ n, inc (phi n) = Frob (inc n))
    (hfixed : ∀ x : G, Frob^[2 ^ a * m] x = x → ∃ n : N, inc n = x)
    (k : F →+* K) (sigma : K →+* K) (hsigma : ∀ x, sigma x = x ^ p)
    (jK : SpecialLinearGroup MatrixSignQuotient.I K →* G)
    (hbase : ∀ A, inc (iota A) = jK (SpecialLinearGroup.map k A))
    (hFrob : ∀ A, Frob (jK A) = jK (SpecialLinearGroup.map sigma A))
    (reg : T0 →* Matrix.GeneralLinearGroup (Fin 2) K) (torusEmbed : Lˣ →* T0)
    (hTbase : ∀ c, torusImageMap jK reg (torusEmbed c) =
      inc (iota (FiniteFieldMatrixCarrier.torus basis c)))
    (hUbase : jK (MatrixNormCarrier.additive (ι := Fin 2) (Multiplicative.ofAdd (1 : K))) =
      inc (iota (FiniteFieldMatrixCarrier.unipotent basis)))
    (F0 : T0 →* T0)
    (hTFrob : ∀ t, Frob (torusImageMap jK reg t) = torusImageMap jK reg (F0 t))
    (hLang0 : ∀ t : T0, ∃ b : T0, b⁻¹ * F0^[2 ^ a * m] b = t)
    (pi : N →* QN) (hpi : Function.Surjective pi)
    (psi : Subgroup.zpowers phi →* MulAut QN)
    (hquotient : ∀ (q : Subgroup.zpowers phi) n, pi ((q : MulAut N) n) = psi q (pi n))
    (houter : ∀ q, psi q ∈ (MulAut.conj : QN →* MulAut QN).range → q = 1)
    (hquotientOrder : orderOf (psi (generatorAut phi)) = 2 ^ a * m)
    (rho : OrdinaryIrreducibleCharacter N)
    (delta : MulAut N) (hm : Odd m) (x : G) (z : N)
    (hdelta : ∀ n, inc (delta n) = x * inc n * x⁻¹)
    (hz : inc z ∈ Subgroup.center G) (hz2 : (inc z) ^ 2 = 1)
    (hFz : Frob (inc z) = inc z) (hLang : x⁻¹ * Frob^[2 ^ a * m] x = inc z)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (hfactor : E7DiagonalPairFieldActorR44.DiagonalFieldFactorization phi delta rho)
    (hsquare : ∃ n : N, delta * delta = MulAut.conj n)
    (hA : BrauerRealisationInput (Ambient phi)) (hN : BrauerRealisationInput N)
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {D : Type} [Group D] (series : D → Set (Irr (normal phi))) (s : D)
    (hparameterOrder : orderOf s = 6)
    (hparameterDiv : 6 ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 6)
    (hocc : embedded phi rho ∈ series s)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (s ^ k))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → D → D)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s))
    {jdK jdD jdU jdW jdI : Type*} {jdH : Type}
  [Field jdK] [Group jdD] [Group jdH] [Finite jdH]
  [Group jdU] [Finite jdU] [Group jdW]
  (jdIota : jdKˣ →* jdD) (jdSigma : MulAut jdKˣ) (jdF : MulAut jdD)
  (jdHcentral : ∀ c d, Commute (jdIota c) d)
  (jdT jdEps : jdKˣ) (jdHeps : jdEps ^ 2 = 1) (jdHt : jdSigma jdT = jdEps * jdT)
  (jdY jdU0 jdW0 : jdD) (jdHy12 : jdY ^ 12 = 1)
  (jdHu : jdU0 * jdY * jdU0⁻¹ = jdY ^ 11)
  (jdHw : jdW0 * jdY * jdW0⁻¹ = jdY ^ 7)
  (jdHuF : jdF jdU0 = jdU0) (jdHwF : jdF jdW0 = jdW0)
  (jdM : Subgroup jdH) [jdM.Normal] [IsCyclic (jdH ⧸ jdM)]
  (jdJ : JordanSource (U := jdU) (W := jdW) (I := jdI) jdIota jdSigma jdF (jdIota jdT * jdY) jdM)
  (jdHcoprime : ∀ gamma : Gamma, (2 * jdJ.oddExponent gamma + 1).Coprime 12)
  (jdWeyl : ℕ → jdW) (jdLabel : jdI)
  (jdHprojection : ∀ m, (2 * m + 1).Coprime 12 → ∀ w,
    jdJ.projection (jdJ.conjugationLabel ((jdIota jdT * jdY) ^ (2 * m + 1))
      (E7OrderSixSelectedPowersR47.selectedConjugator jdU0 jdW0 (2 * m + 1)) jdLabel) w =
      jdJ.projection jdLabel (jdWeyl m * w * (jdWeyl m)⁻¹))
  (jdFieldH : MulAut jdH) (jdFieldLabel : Equiv.Perm jdI)
  (jdHfieldCharacter : ∀ h, jdJ.character (jdIota jdT * jdY) jdLabel (jdFieldH h) =
    jdJ.character ((jdIota jdT * jdY) ^ p) (jdFieldLabel jdLabel) h)
  (jdFieldWeyl : jdW)
  (jdHfieldProjection : ∀ w, jdJ.projection (jdFieldLabel jdLabel) w =
    jdJ.projection jdLabel (jdFieldWeyl * w * jdFieldWeyl⁻¹))
  (jdTau : jdI → jdI) (jdHtau : Function.Involutive jdTau)
  (jdHJ : Function.Injective (jdJ.character (jdIota jdT * jdY)))
  (jdHminus : jdSigma (-1) = -1)
  (jdLineEquiv : fixed jdSigma.toMonoidHom 1 ≃* (jdH ⧸ jdM →* ℂˣ))
  (jdHline : ∀ c : fixed jdSigma.toMonoidHom 1, jdJ.quotientLine c.val c.property = jdLineEquiv c)
  (jdNorm : jdD →* jdKˣ) (jdHnorm : ∀ c, jdNorm (jdIota c) = c ^ 2)
  (jdHclass : ∀ c : fixed jdSigma.toMonoidHom 1, ∀ i j : jdI,
    (jdJ.character (jdIota jdT * jdY) i).twist ((jdLineEquiv c).comp (QuotientGroup.mk' jdM)) =
      jdJ.character (jdIota jdT * jdY) j → ∃ g : jdD,
        g * (jdIota c.val * (jdIota jdT * jdY)) * g⁻¹ = jdIota jdT * jdY)
  (jdNw : jdD) (jdHnw : jdF jdNw = jdNw)
  (jdHswap : jdNw * (jdIota jdT * jdY) * jdNw⁻¹ = jdIota (-1) * (jdIota jdT * jdY))
  (jdHcomponent : ∀ i w,
    jdJ.projection (jdJ.conjugationLabel (jdIota jdT * jdY) jdNw i) w = jdJ.projection (jdTau i) w)
  (jdHodd : (-1 : jdK) ≠ 1)

    (jdEmbedding : N ≃* jdM) (jdHfixed : jdTau jdLabel = jdLabel)
    (jdHfieldEmbedding : ∀ n : N, jdFieldH (jdEmbedding n : jdH) = (jdEmbedding (phi n) : jdH))
    (jdHregularForm : ∀ g : jdH, ∃ n : jdM,
      MulAut.conjNormal g = MulAut.conj n ∨
        MulAut.conjNormal g = MulAut.conj n * MulAut.congr jdEmbedding delta)
    (jdHconstituent : Irr.LiesAbove jdM.subtype
      (Irr.ofOrdinary (rho.pullbackOfEquiv jdEmbedding.symm)) (jdJ.character (jdIota jdT * jdY) jdLabel)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      HEq Q.pair.upper ((hA.realise X.val.realization).representation) ∧
      Q.pair.lowerDimension = 1 ∧
      X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * 2 ^ a * p) := by
  obtain ⟨hdistinct, htrace, hsum, hpair⟩ :=
    E7OrderSixOriginalFixedPairR47.original_fixed_pair
      (iota := jdIota) (sigma := jdSigma) (F := jdF)
      (hcentral := jdHcentral) (t := jdT) (eps := jdEps)
      (heps := jdHeps) (ht := jdHt) (y := jdY)
      (u := jdU0) (w := jdW0) (hy12 := jdHy12) (hu := jdHu) (hw := jdHw)
      (huF := jdHuF) (hwF := jdHwF) (M := jdM) (J := jdJ) (hcoprime := jdHcoprime)
      (weyl := jdWeyl) (hprojection := jdHprojection) (fieldH := jdFieldH)
      (fieldLabel := jdFieldLabel) (p := p) (hp := hodd) (hp12 := hp12)
      (hfieldCharacter := jdHfieldCharacter) (fieldWeyl := jdFieldWeyl) (hfieldProjection := jdHfieldProjection)
      (tau := jdTau) (htau := jdHtau) (hJ := jdHJ)
      (hminus := jdHminus) (lineEquiv := jdLineEquiv) (hline := jdHline)
      (norm := jdNorm) (hnorm := jdHnorm) (hclass := jdHclass)
      (nw := jdNw) (hnw := jdHnw) (hswap := jdHswap)
      (hcomponent := jdHcomponent) (hodd := jdHodd) (rho := rho)
      (phi := phi) (delta := delta) (embedding := jdEmbedding)
      (label := jdLabel) (hfixed := jdHfixed) (hfieldEmbedding := jdHfieldEmbedding)
      (hregularForm := jdHregularForm) (hconstituent := jdHconstituent)
  have hne : ¬ ∀ n, rho.character (delta n) = rho.character n := by
    intro he
    apply hdistinct
    apply Irr.ext
    intro n
    exact (he n).symm
  have hsupport : ∀ ell : ℕ, ell.Prime → ell ∣ 6 → ell = 2 ∨ ell = 3 := by
    intro ell hell hdiv
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hdiv
    interval_cases ell
    · exact False.elim ((by decide : ¬ Nat.Prime 0) hell)
    · exact False.elim ((by decide : ¬ Nat.Prime 1) hell)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hell)
    · exact False.elim ((by decide : ¬ (5 : ℕ) ∣ 6) hdiv)
    · exact False.elim ((by decide : ¬ Nat.Prime 6) hell)
  exact E7DiagonalPairSmoothOrderR45.original_matched iota basis
    p a m hp hodd hF hL hker hnoncomm hZ phi inc hinc Frob hphi hfixed
    k sigma hsigma jK hbase hFrob reg torusEmbed hTbase hUbase F0 hTFrob hLang0
    pi hpi psi hquotient houter hquotientOrder rho delta hm x z hdelta hz hz2 hFz hLang
    hform hfactor hsquare hne hsum hpair hA hN hNormal hMiddle
    series s 6 hsupport hparameterOrder hparameterDiv zeta hzeta hocc hSFT
    hpartition perm hperm Fbasis residue hpublished hCE

end Feit.E7OrderSixOriginalPairedMatchedR48
