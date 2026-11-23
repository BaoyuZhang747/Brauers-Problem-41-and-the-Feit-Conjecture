import Feit.E7DiagonalPairOriginalMatchedR44
import Feit.E7A7OriginalCharacterSourceR44

/-! The original A7 character conclusion for either rational form.
The label is an actual partition of eight in the same full centralizer family.
The source derives rationality and field stability of the SAME two-constituent
restriction; the original diagonal-pair theorem then constructs the full-actor
matched pair, preserving its actual upper representation. No rational-pair,
field-stability, upper extension, lower character or matched-pair premise.
Full family exhaustion and the original source/model/Clifford dictionaries
are separate from this same-character theorem. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.E7A7OriginalMatchedR44
open Matrix NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44
open E7RationalOriginalCoverR44 E7OriginalProductLineR38 E7OriginalTorusLiftR38

variable {F L N : Type} [Field F] [Field L] [Algebra F L] [Group N] [Fintype N]
  (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)

theorem original_matched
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
    (hdistinct : Irr.ofOrdinary rho ≠ Irr.ofOrdinary (rho.pullbackOfEquiv delta))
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
    {Cdual Ddual H U W V : Type*} [CommGroup Cdual] [Group Ddual]
    [Group H] [Finite H] [Group U] [Finite U] [Group W] [Fintype W]
    (iotaDual : Cdual →* Ddual) (sigmaDual : MulAut Cdual) (Fdual : MulAut Ddual)
    (hcentralDual : ∀ c d, Commute (iotaDual c) d)
    (tauDual epsDual : Cdual) (hepsDual : epsDual ^ 2 = 1)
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
    (hrestriction : ∀ n : N, J.character (iotaDual tauDual * y) label (embedding n : H) =
      rho.character n + rho.character (delta n))
    (hfieldEmbedding : ∀ n : N, fieldH (embedding n : H) = (embedding (phi n) : H)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      HEq Q.pair.upper ((hA.realise X.val.realization).representation) ∧
      Q.pair.lowerDimension = 1 ∧
      X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * 2 ^ a * p) := by
  have hne : ¬ ∀ n, rho.character (delta n) = rho.character n := by
    intro he
    apply hdistinct
    apply Irr.ext
    intro n
    exact (he n).symm
  have hsum := E7A7OriginalCharacterSourceR44.rational_pair
    (iota := iotaDual) (sigma := sigmaDual) (F := Fdual) (hcentral := hcentralDual)
    (tau := tauDual) (eps := epsDual) (heps := hepsDual) (htau := htauDual)
    (y := y) (inverter := inverter) (hy4 := hy4) (hinverter := hinverter)
    (hinverterF := hinverterF) (M := M) (J := J)
    (rho := rho) (delta := delta) (embedding := embedding) (label := label)
    (hrestriction := hrestriction)
  have hpair := E7A7OriginalCharacterSourceR44.field_pair
    (iota := iotaDual) (sigma := sigmaDual) (F := Fdual) (hcentral := hcentralDual)
    (tau := tauDual) (eps := epsDual) (heps := hepsDual) (htau := htauDual)
    (y := y) (inverter := inverter) (hy4 := hy4) (hinverter := hinverter)
    (hinverterF := hinverterF) (M := M) (J := J)
    (fieldH := fieldH) (fieldLabel := fieldLabel) (p := p) (hp := hodd)
    (hfieldCharacter := hfieldCharacter) (cover := cover) (hres := hres)
    (weylCharacter := weylCharacter) (R := R) (scale := scale) (shift := shift)
    (hformula := hformula) (fieldV := fieldV) (weyl := weyl) (hshift := hshift)
    (hfieldUnipotent := hfieldUnipotent) (hfieldR := hfieldR)
    (rho := rho) (phi := phi) (delta := delta) (embedding := embedding) (label := label)
    (hrestriction := hrestriction) (hfieldEmbedding := hfieldEmbedding)
  exact E7DiagonalPairOriginalMatchedR44.original_matched iota basis
    p a m hp hodd hF hL hker hnoncomm hZ phi inc hinc Frob hphi hfixed
    k sigma hsigma jK hbase hFrob reg torusEmbed hTbase hUbase F0 hTFrob hLang0
    pi hpi psi hquotient houter hquotientOrder rho delta hm x z hdelta hz hz2 hFz hLang
    hform hfactor hsquare hne hsum hpair hA hN hNormal hMiddle
    series s 2 (Or.inl rfl) hparameterOrder hparameterDiv zeta hzeta hocc hSFT
    hpartition perm hperm Fbasis residue hpublished hCE

end Feit.E7A7OriginalMatchedR44
