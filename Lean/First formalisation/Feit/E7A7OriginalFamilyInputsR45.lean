import Feit.E7A7OriginalFamilyR44

/-! Raw original A7 family inputs, retained once for the two-form join.
This record copies the exact passed original_all44 telescope. It carries
source/model geometry and published applicability, never an extension,
character census, pair or matched output. The consumer is only a typed
application of the retained theorem; this packaging earns no independent
mathematical progress credit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.E7A7OriginalFamilyInputsR45
open Matrix NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44
open E7RationalOriginalCoverR44 E7OriginalProductLineR38 E7OriginalTorusLiftR38

open E7A7OriginalFamilyR44

structure FamilySource (N : Type) [Group N] [Fintype N] where
  F : Type
  L : Type
  [fieldF : Field F]
  [fieldL : Field L]
  [algebraFL : Algebra F L]
  iota : SpecialLinearGroup MatrixSignQuotient.I F →* N
  basis : Module.Basis (Fin 2) F L
  [sourceInstance3 : Finite F]
  [sourceInstance4 : Finite L]
  K : Type
  G : Type
  T0 : Type
  QN : Type
  [sourceInstance5 : Field K]
  [sourceInstance6 : Group G]
  [sourceInstance7 : CommGroup T0]
  [sourceInstance8 : Group QN]
  p : ℕ
  a : ℕ
  m : ℕ
  hp : p.Prime
  hodd : Odd p
  [sourceInstance9 : CharP F p]
  hF : Nat.card F = p
  hL : Nat.card L = p ^ 2
  hker : iota.ker = MatrixSignQuotient.signs F
  hnoncomm : ¬ IsMulCommutative N
  hZ : Nat.card (Subgroup.center N) = 2
  phi : MulAut N
  inc : N →* G
  hinc : Function.Injective inc
  Frob : G →* G
  hphi : ∀ n, inc (phi n) = Frob (inc n)
  hfixed : ∀ x : G, Frob^[2 ^ a * m] x = x → ∃ n : N, inc n = x
  k : F →+* K
  sigma : K →+* K
  hsigma : ∀ x, sigma x = x ^ p
  jK : SpecialLinearGroup MatrixSignQuotient.I K →* G
  hbase : ∀ A, inc (iota A) = jK (SpecialLinearGroup.map k A)
  hFrob : ∀ A, Frob (jK A) = jK (SpecialLinearGroup.map sigma A)
  reg : T0 →* Matrix.GeneralLinearGroup (Fin 2) K
  torusEmbed : Lˣ →* T0
  hTbase : ∀ c, torusImageMap jK reg (torusEmbed c) =
      inc (iota (FiniteFieldMatrixCarrier.torus basis c))
  hUbase : jK (MatrixNormCarrier.additive (ι := Fin 2) (Multiplicative.ofAdd (1 : K))) =
      inc (iota (FiniteFieldMatrixCarrier.unipotent basis))
  F0 : T0 →* T0
  hTFrob : ∀ t, Frob (torusImageMap jK reg t) = torusImageMap jK reg (F0 t)
  hLang0 : ∀ t : T0, ∃ b : T0, b⁻¹ * F0^[2 ^ a * m] b = t
  pi : N →* QN
  hpi : Function.Surjective pi
  psi : Subgroup.zpowers phi →* MulAut QN
  hquotient : ∀ (q : Subgroup.zpowers phi) n, pi ((q : MulAut N) n) = psi q (pi n)
  houter : ∀ q, psi q ∈ (MulAut.conj : QN →* MulAut QN).range → q = 1
  hquotientOrder : orderOf (psi (generatorAut phi)) = 2 ^ a * m
  delta : MulAut N
  hm : Odd m
  x : G
  z : N
  hdelta : ∀ n, inc (delta n) = x * inc n * x⁻¹
  hz : inc z ∈ Subgroup.center G
  hz2 : (inc z) ^ 2 = 1
  hFz : Frob (inc z) = inc z
  hLang : x⁻¹ * Frob^[2 ^ a * m] x = inc z
  hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta
  hfactor : ∀ rho : OrdinaryIrreducibleCharacter N,
      E7DiagonalPairFieldActorR44.DiagonalFieldFactorization phi delta rho
  hsquare : ∃ n : N, delta * delta = MulAut.conj n
  hA : BrauerRealisationInput (Ambient phi)
  hN : BrauerRealisationInput N
  hNormal : BrauerRealisationInput (normal phi)
  hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a))
  D : Type
  [sourceInstance10 : Group D]
  series : D → Set (Irr (normal phi))
  s : D
  hparameterOrder : orderOf s = 2
  hparameterDiv : 2 ∣ Monoid.exponent (normal phi)
  zeta : cyclotomicClosure
  hzeta : IsPrimitiveRoot zeta 2
  hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (s ^ k)
  hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t
  perm : Ambient phi → D → D
  hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t)
  Fbasis : IntermediateField ℚ ℂ
  [sourceInstance11 : NumberField Fbasis]
  residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell
  hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi)
  hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s)
  Kdual : Type
  Ddual : Type
  U : Type
  W : Type
  V : Type
  H : Type
  [sourceInstance12 : Field Kdual]
  [sourceInstance13 : Group Ddual]
  [sourceInstance14 : Group H]
  [sourceInstance15 : Finite H]
  [sourceInstance16 : Group U]
  [sourceInstance17 : Finite U]
  [sourceInstance18 : Group W]
  [sourceInstance19 : Fintype W]
  iotaDual : Kdualˣ →* Ddual
  sigmaDual : MulAut Kdualˣ
  Fdual : MulAut Ddual
  hcentralDual : ∀ c d, Commute (iotaDual c) d
  tauDual : Kdualˣ
  epsDual : Kdualˣ
  hepsDual : epsDual ^ 2 = 1
  htauDual : sigmaDual tauDual = epsDual * tauDual
  y : Ddual
  inverter : Ddual
  hy4 : y ^ 4 = 1
  hinverter : inverter * y ^ 3 * inverter⁻¹ = y
  hinverterF : Fdual inverter = inverter
  M : Subgroup H
  [sourceInstance20 : M.Normal]
  J : B3OriginalJordanTwistR44.JordanSource
      (U := U) (W := W) (I := PartitionJordanStringsR3.PartitionOf 8)
      iotaDual sigmaDual Fdual (iotaDual tauDual * y) M
  fieldH : MulAut H
  fieldLabel : Equiv.Perm (PartitionJordanStringsR3.PartitionOf 8)
  hfieldCharacter : ∀ i h, J.character (iotaDual tauDual * y) i (fieldH h) =
      J.character ((iotaDual tauDual * y) ^ p) (fieldLabel i) h
  cover : V → U
  hres : Function.Injective (fun i => fun v => J.unipotent i (cover v))
  weylCharacter : PartitionJordanStringsR3.PartitionOf 8 → Irr W
  R : W → V → ℂ
  scale : PartitionJordanStringsR3.PartitionOf 8 → ℂ
  shift : W
  hformula : ∀ i v, J.unipotent i (cover v) =
      scale i * ∑ w : W, weylCharacter i (w * shift) * R w v
  fieldV : V → V
  weyl : W
  hshift : Commute weyl shift
  hfieldUnipotent : ∀ i v, J.unipotent (fieldLabel i) (cover v) =
      J.unipotent i (cover (fieldV v))
  hfieldR : ∀ w v, R w (fieldV v) = R (weyl * w * weyl⁻¹) v
  embedding : N ≃* M
  hfieldEmbedding : ∀ n : N, fieldH (embedding n : H) = (embedding (phi n) : H)
  hscalarOdd : (-1 : Kdual) ≠ 1
  hminusDual : sigmaDual (-1) = -1
  lineEquiv : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ)
  hline : ∀ c : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1,
      J.quotientLine c.val c.property = lineEquiv c
  normDual : Ddual →* Kdualˣ
  hnormDual : ∀ c, normDual (iotaDual c) = c ^ 2
  hclass : ∀ c : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1,
      ∀ i j : PartitionJordanStringsR3.PartitionOf 8,
      (J.character (iotaDual tauDual * y) i).twist
        ((lineEquiv c).comp (QuotientGroup.mk' M)) = J.character (iotaDual tauDual * y) j →
        ∃ g : Ddual, g * (iotaDual c.val * (iotaDual tauDual * y)) * g⁻¹ = iotaDual tauDual * y
  hswap : inverter * (iotaDual tauDual * y) * inverter⁻¹ =
      iotaDual (-1) * (iotaDual tauDual * y)
  [sourceInstance21 : IsCyclic (H ⧸ M)]
  hregularForm : ∀ g : H, ∃ n : M,
      MulAut.conjNormal g = MulAut.conj n ∨
        MulAut.conjNormal g = MulAut.conj n * MulAut.congr embedding delta
  hJ : Function.Injective (J.character (iotaDual tauDual * y))
  EN : Set (Irr M)
  hocc : ∀ i chi, Irr.LiesAbove M.subtype chi (J.character (iotaDual tauDual * y) i) → chi ∈ EN
  hcover : ∀ chi ∈ EN, ∃ i, Irr.LiesAbove M.subtype chi (J.character (iotaDual tauDual * y) i)
  hoccNormal : ∀ chi : Irr N, VirtualFiberProduct.pullbackIrr embedding.symm chi ∈ EN →
      embedded phi chi.realization ∈ series s

attribute [instance] FamilySource.fieldF FamilySource.fieldL FamilySource.algebraFL FamilySource.sourceInstance3 FamilySource.sourceInstance4 FamilySource.sourceInstance5 FamilySource.sourceInstance6 FamilySource.sourceInstance7 FamilySource.sourceInstance8 FamilySource.sourceInstance9 FamilySource.sourceInstance10 FamilySource.sourceInstance11 FamilySource.sourceInstance12 FamilySource.sourceInstance13 FamilySource.sourceInstance14 FamilySource.sourceInstance15 FamilySource.sourceInstance16 FamilySource.sourceInstance17 FamilySource.sourceInstance18 FamilySource.sourceInstance19 FamilySource.sourceInstance20 FamilySource.sourceInstance21

namespace FamilySource
variable {N : Type} [Group N] [Fintype N]

theorem all (P : FamilySource N) :
    Nat.card (originalSeries P.embedding P.EN) = 44 ∧
      ∀ chi : originalSeries P.embedding P.EN,
      ∃ X : CharacterExtensions (normal P.phi) (embedded P.phi chi.val.realization),
      ∃ Q : CyclotomicMatchedPairRealization N chi.val.realization (characterStabilizer chi.val),
        Q.pair.alpha.field = cyclotomicField (PrimeFieldMatrixCarrier.torusOrder P.p * P.p) ∧
        Q.pair.upperDimension = X.val.realization.degree ∧
        HEq Q.pair.upper ((P.hA.realise X.val.realization).representation) ∧
        Q.pair.lowerDimension = 1 ∧
        X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder P.p * 2 ^ P.a * P.p) := by
  exact E7A7OriginalFamilyR44.original_all44
    P.iota P.basis P.p P.a P.m P.hp P.hodd P.hF
    P.hL P.hker P.hnoncomm P.hZ P.phi P.inc P.hinc P.Frob
    P.hphi P.hfixed P.k P.sigma P.hsigma P.jK P.hbase P.hFrob
    P.reg P.torusEmbed P.hTbase P.hUbase P.F0 P.hTFrob P.hLang0 P.pi
    P.hpi P.psi P.hquotient P.houter P.hquotientOrder P.delta P.hm P.x
    P.z P.hdelta P.hz P.hz2 P.hFz P.hLang P.hform P.hfactor
    P.hsquare P.hA P.hN P.hNormal P.hMiddle P.series P.s P.hparameterOrder
    P.hparameterDiv P.zeta P.hzeta P.hSFT P.hpartition P.perm P.hperm P.Fbasis
    P.residue P.hpublished P.hCE P.iotaDual P.sigmaDual P.Fdual P.hcentralDual P.tauDual
    P.epsDual P.hepsDual P.htauDual P.y P.inverter P.hy4 P.hinverter P.hinverterF
    P.M P.J P.fieldH P.fieldLabel P.hfieldCharacter P.cover P.hres P.weylCharacter
    P.R P.scale P.shift P.hformula P.fieldV P.weyl P.hshift P.hfieldUnipotent
    P.hfieldR P.embedding P.hfieldEmbedding P.hscalarOdd P.hminusDual P.lineEquiv P.hline P.normDual
    P.hnormDual P.hclass P.hswap P.hregularForm P.hJ P.EN P.hocc P.hcover
    P.hoccNormal

end FamilySource
end Feit.E7A7OriginalFamilyInputsR45
