import Feit.E7A7OriginalMatchedR44
import Feit.E7A7OriginalSelfTwistsR44
import Feit.E7A7OriginalPairRestrictionR44

/-! The original A7 matched conclusion for any actual constituent of the
same full regular-character family. The dual scalar map and rational n0
produce the two-count; actual Clifford conjugacy and multiplicity one produce
the named diagonal pair. Those deductions feed the same original Jordan/
field-source and full-actor matched theorem. No pair distinctness, pair trace,
rationality, field-stability, upper extension or matched pair is assumed.
The remaining raw regular-embedding/Jordan/model inputs are explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.E7A7OriginalConstituentMatchedR44
open Matrix NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44
open E7RationalOriginalCoverR44 E7OriginalProductLineR38 E7OriginalTorusLiftR38

variable {F L N : Type} [Field F] [Field L] [Algebra F L] [Group N] [Fintype N]
  (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)

theorem original_constituent_matched
    [Finite F] [Finite L]
    {K G T0 QN : Type*} [Field K] [Group G] [CommGroup T0] [Group QN]
    (p a m : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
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
    (hparameterOrder : orderOf s = 2)
    (hparameterDiv : 2 ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 2)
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
    {Kdual Ddual U W V : Type*} {H : Type} [Field Kdual] [Group Ddual]
    [Group H] [Finite H] [Group U] [Finite U] [Group W] [Fintype W]
    (iotaDual : Kdualˣ →* Ddual) (sigmaDual : MulAut Kdualˣ) (Fdual : MulAut Ddual)
    (hcentralDual : ∀ c d, Commute (iotaDual c) d)
    (tauDual epsDual : Kdualˣ) (hepsDual : epsDual ^ 2 = 1)
    (htauDual : sigmaDual tauDual = epsDual * tauDual)
    (y inverter : Ddual) (hy4 : y ^ 4 = 1)
    (hinverter : inverter * y ^ 3 * inverter⁻¹ = y)
    (hinverterF : Fdual inverter = inverter)
    (M : Subgroup H) [M.Normal]
    (J : B3OriginalJordanTwistR44.JordanSource
      (U := U) (W := W) (I := PartitionJordanStringsR3.PartitionOf 8)
      iotaDual sigmaDual Fdual (iotaDual tauDual * y) M)
    (fieldH : MulAut H) (fieldLabel : Equiv.Perm (PartitionJordanStringsR3.PartitionOf 8))
    (hfieldCharacter : ∀ i h, J.character (iotaDual tauDual * y) i (fieldH h) =
      J.character ((iotaDual tauDual * y) ^ p) (fieldLabel i) h)
    (cover : V → U)
    (hres : Function.Injective (fun i => fun v => J.unipotent i (cover v)))
    (weylCharacter : PartitionJordanStringsR3.PartitionOf 8 → Irr W)
    (R : W → V → ℂ) (scale : PartitionJordanStringsR3.PartitionOf 8 → ℂ) (shift : W)
    (hformula : ∀ i v, J.unipotent i (cover v) =
      scale i * ∑ w : W, weylCharacter i (w * shift) * R w v)
    (fieldV : V → V) (weyl : W) (hshift : Commute weyl shift)
    (hfieldUnipotent : ∀ i v, J.unipotent (fieldLabel i) (cover v) =
      J.unipotent i (cover (fieldV v)))
    (hfieldR : ∀ w v, R w (fieldV v) = R (weyl * w * weyl⁻¹) v)
    (embedding : N ≃* M) (label : PartitionJordanStringsR3.PartitionOf 8)
    (hfieldEmbedding : ∀ n : N, fieldH (embedding n : H) = (embedding (phi n) : H))
    (hscalarOdd : (-1 : Kdual) ≠ 1) (hminusDual : sigmaDual (-1) = -1)
    (lineEquiv : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
    (hline : ∀ c : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1,
      J.quotientLine c.val c.property = lineEquiv c)
    (normDual : Ddual →* Kdualˣ) (hnormDual : ∀ c, normDual (iotaDual c) = c ^ 2)
    (hclass : ∀ c : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1,
      (J.character (iotaDual tauDual * y) label).twist
        ((lineEquiv c).comp (QuotientGroup.mk' M)) = J.character (iotaDual tauDual * y) label →
        ∃ g : Ddual, g * (iotaDual c.val * (iotaDual tauDual * y)) * g⁻¹ = iotaDual tauDual * y)
    (hswap : inverter * (iotaDual tauDual * y) * inverter⁻¹ =
      iotaDual (-1) * (iotaDual tauDual * y))
    [IsCyclic (H ⧸ M)]
    (hregularForm : ∀ g : H, ∃ n : M,
      MulAut.conjNormal g = MulAut.conj n ∨
        MulAut.conjNormal g = MulAut.conj n * MulAut.congr embedding delta)
    (hconstituent : Irr.LiesAbove M.subtype
      (Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm))
      (J.character (iotaDual tauDual * y) label)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      HEq Q.pair.upper ((hA.realise X.val.realization).representation) ∧
      Q.pair.lowerDimension = 1 ∧
      X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * 2 ^ a * p) := by
  have hcard := E7A7OriginalSelfTwistsR44.original_constituents_card
    iotaDual sigmaDual Fdual (iotaDual tauDual * y) M J label hminusDual
    lineEquiv hline normDual hnormDual hclass inverter hinverterF hswap hscalarOdd
  obtain ⟨hne, htrace⟩ := E7A7OriginalPairRestrictionR44.literal_pair_sum M
    (MulAut.congr embedding delta) hregularForm (J.character (iotaDual tauDual * y) label)
    (Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm)) hconstituent hcard
  have hdistinct : Irr.ofOrdinary rho ≠ Irr.ofOrdinary (rho.pullbackOfEquiv delta) := by
    intro he
    apply hne
    apply Irr.ext
    intro n
    rw [Irr.automorphism_apply]
    change rho.character (embedding.symm n) =
      rho.character (embedding.symm (embedding (delta (embedding.symm n))))
    rw [embedding.symm_apply_apply]
    exact congrArg (fun chi : Irr N => chi (embedding.symm n)) he
  have hrestriction : ∀ n : N,
      J.character (iotaDual tauDual * y) label (embedding n : H) =
        rho.character n + rho.character (delta n) := by
    intro n
    have ht := htrace (embedding n)
    change J.character (iotaDual tauDual * y) label (embedding n : H) =
      rho.character (embedding.symm (embedding n)) +
        rho.character (embedding.symm (embedding (delta (embedding.symm (embedding n))))) at ht
    simpa only [embedding.symm_apply_apply] using ht
  exact E7A7OriginalMatchedR44.original_matched iota basis
    p a m hp hodd hF hL hker hnoncomm hZ phi inc hinc Frob hphi hfixed
    k sigma hsigma jK hbase hFrob reg torusEmbed hTbase hUbase F0 hTFrob hLang0
    pi hpi psi hquotient houter hquotientOrder rho delta hm x z hdelta hz hz2 hFz hLang
    hform hfactor hsquare hdistinct hA hN hNormal hMiddle
    series s hparameterOrder hparameterDiv zeta hzeta hocc hSFT
    hpartition perm hperm Fbasis residue hpublished hCE
    iotaDual sigmaDual Fdual hcentralDual tauDual epsDual hepsDual htauDual
    y inverter hy4 hinverter hinverterF M J fieldH fieldLabel hfieldCharacter
    cover hres weylCharacter R scale shift hformula fieldV weyl hshift
    hfieldUnipotent hfieldR embedding label hrestriction hfieldEmbedding

end Feit.E7A7OriginalConstituentMatchedR44
