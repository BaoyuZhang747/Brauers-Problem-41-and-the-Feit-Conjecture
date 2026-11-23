import Feit.E7D4OriginalPairedMatchedR45
import Feit.E7D4OriginalBranchCensusR46

/-! One original D4 family supplies BOTH constituent packets and the
full-actor paired conclusion. These raw inputs copy the passed original
paired telescope, varying the actual constituent only. No matched, pair
trace, extension, rationality or census result is a record field.
The record and forwarding lemma earn no independent mathematical credit;
the subsequent literal-family connection is their purpose. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalFamilyInputsR46
open Matrix NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44
open E7RationalOriginalCoverR44 E7OriginalProductLineR38 E7OriginalTorusLiftR38
open E7D4OriginalSelectedJordanR45 EndomorphismFixedPeriodR11


structure FamilySource (N : Type) [Group N] [Fintype N] (I : Type) (tau : I → I) where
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
  hfactor : ∀ rho : OrdinaryIrreducibleCharacter N, E7DiagonalPairFieldActorR44.DiagonalFieldFactorization phi delta rho
  hsquare : ∃ n : N, delta * delta = MulAut.conj n
  hA : BrauerRealisationInput (Ambient phi)
  hN : BrauerRealisationInput N
  hNormal : BrauerRealisationInput (normal phi)
  hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a))
  D : Type
  [sourceInstance10 : Group D]
  series : D → Set (Irr (normal phi))
  s : D
  hparameterOrder : orderOf s = 4
  hparameterDiv : 4 ∣ Monoid.exponent (normal phi)
  zeta : cyclotomicClosure
  hzeta : IsPrimitiveRoot zeta 4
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
  jdK : Type
  jdD : Type
  jdU : Type
  jdW : Type
  jdH : Type
  [sourceInstance12 : Field jdK]
  [sourceInstance13 : Group jdD]
  [sourceInstance14 : Group jdH]
  [sourceInstance15 : Finite jdH]
  [sourceInstance16 : Group jdU]
  [sourceInstance17 : Finite jdU]
  [sourceInstance18 : Group jdW]
  jdIota : jdKˣ →* jdD
  jdSigma : MulAut jdKˣ
  jdF : MulAut jdD
  jdHcentral : ∀ c d, Commute (jdIota c) d
  jdT : jdKˣ
  jdEps : jdKˣ
  jdHeps : jdEps ^ 2 = 1
  jdHt : jdSigma jdT = jdEps * jdT
  jdY : jdD
  jdR : jdD
  jdHy4 : jdY ^ 4 = 1
  jdHr : jdR * jdY ^ 3 * jdR⁻¹ = jdY
  jdHrF : jdF jdR = jdR
  jdM : Subgroup jdH
  [sourceInstance19 : jdM.Normal]
  [sourceInstance20 : IsCyclic (jdH ⧸ jdM)]
  jdJ : JordanSource (U := jdU) (W := jdW) (I := I) jdIota jdSigma jdF (jdIota jdT * jdY) jdM
  jdWeyl : ℕ → jdW
  jdHprojection : ∀ m i w,
    jdJ.projection (jdJ.conjugationLabel ((jdIota jdT * jdY) ^ (2 * m + 1)) (selectedInverter jdR m) i) w =
      jdJ.projection i (jdWeyl m * w * (jdWeyl m)⁻¹)
  jdFieldH : MulAut jdH
  jdFieldLabel : Equiv.Perm I
  jdHfieldCharacter : ∀ i h, jdJ.character (jdIota jdT * jdY) i (jdFieldH h) =
    jdJ.character ((jdIota jdT * jdY) ^ p) (jdFieldLabel i) h
  jdFieldWeyl : jdW
  jdHfieldProjection : ∀ i w, jdJ.projection (jdFieldLabel i) w =
    jdJ.projection i (jdFieldWeyl * w * jdFieldWeyl⁻¹)
  jdHtau : Function.Involutive tau
  jdHJ : Function.Injective (jdJ.character (jdIota jdT * jdY))
  jdHminus : jdSigma (-1) = -1
  jdLineEquiv : fixed jdSigma.toMonoidHom 1 ≃* (jdH ⧸ jdM →* ℂˣ)
  jdHline : ∀ c : fixed jdSigma.toMonoidHom 1, jdJ.quotientLine c.val c.property = jdLineEquiv c
  jdNorm : jdD →* jdKˣ
  jdHnorm : ∀ c, jdNorm (jdIota c) = c ^ 2
  jdHclass : ∀ c : fixed jdSigma.toMonoidHom 1, ∀ i j : I,
    (jdJ.character (jdIota jdT * jdY) i).twist ((jdLineEquiv c).comp (QuotientGroup.mk' jdM)) =
      jdJ.character (jdIota jdT * jdY) j → ∃ g : jdD,
        g * (jdIota c.val * (jdIota jdT * jdY)) * g⁻¹ = jdIota jdT * jdY
  jdNw : jdD
  jdHnw : jdF jdNw = jdNw
  jdHswap : jdNw * (jdIota jdT * jdY) * jdNw⁻¹ = jdIota (-1) * (jdIota jdT * jdY)
  jdHcomponent : ∀ i w,
    jdJ.projection (jdJ.conjugationLabel (jdIota jdT * jdY) jdNw i) w = jdJ.projection (tau i) w
  jdHodd : (-1 : jdK) ≠ 1
  jdEmbedding : N ≃* jdM
  jdHfieldEmbedding : ∀ n : N, jdFieldH (jdEmbedding n : jdH) = (jdEmbedding (phi n) : jdH)
  jdHregularForm : ∀ g : jdH, ∃ n : jdM,
      MulAut.conjNormal g = MulAut.conj n ∨
        MulAut.conjNormal g = MulAut.conj n * MulAut.congr jdEmbedding delta
  EN : Set (Irr jdM)
  hInto : ∀ i rho, Irr.LiesAbove jdM.subtype rho (jdJ.character (jdIota jdT * jdY) i) → rho ∈ EN
  hFrom : ∀ rho ∈ EN, ∃ i, Irr.LiesAbove jdM.subtype rho (jdJ.character (jdIota jdT * jdY) i)
  hSeries : ∀ chi : Irr N, VirtualFiberProduct.pullbackIrr jdEmbedding.symm chi ∈ EN → embedded phi chi.realization ∈ series s

attribute [instance] FamilySource.fieldF FamilySource.fieldL FamilySource.algebraFL FamilySource.sourceInstance3 FamilySource.sourceInstance4 FamilySource.sourceInstance5 FamilySource.sourceInstance6 FamilySource.sourceInstance7 FamilySource.sourceInstance8 FamilySource.sourceInstance9 FamilySource.sourceInstance10 FamilySource.sourceInstance11 FamilySource.sourceInstance12 FamilySource.sourceInstance13 FamilySource.sourceInstance14 FamilySource.sourceInstance15 FamilySource.sourceInstance16 FamilySource.sourceInstance17 FamilySource.sourceInstance18 FamilySource.sourceInstance19 FamilySource.sourceInstance20

namespace FamilySource
variable {N I : Type} [Group N] [Fintype N] {tau : I → I}

/-- The same Jordan character map and component action feed the census. -/
def componentSource (P : FamilySource N I tau) : E7D4OriginalSeriesCensusR45.ComponentSource I tau where
  K := P.jdK
  D := P.jdD
  H := P.jdH
  iota := P.jdIota
  sigma := P.jdSigma
  F := P.jdF
  s := P.jdIota P.jdT * P.jdY
  M := P.jdM
  character := P.jdJ.character
  hJ := P.jdHJ
  hminus := P.jdHminus
  lineEquiv := P.jdLineEquiv
  norm := P.jdNorm
  hnorm := P.jdHnorm
  hclass := P.jdHclass
  nw := P.jdNw
  hnw := P.jdHnw
  hswap := P.jdHswap
  hconjugation := by
    intro _ i
    have he := P.jdJ.conjugation_character (P.jdIota P.jdT * P.jdY) P.jdNw P.jdHnw i
    rw [E7D4OriginalSelectedJordanR45.component_label P.jdIota P.jdSigma P.jdF
      (P.jdIota P.jdT * P.jdY) P.jdM P.jdJ P.jdNw tau P.jdHcomponent] at he
    exact he
  hcentral := by
    intro i h
    have he := P.jdJ.central_character (-1) P.jdHminus i h
    rw [E7D4OriginalSelectedJordanR45.central_label_fixed P.jdIota P.jdSigma P.jdF
      (P.jdIota P.jdT * P.jdY) P.jdM P.jdJ (-1) P.jdHminus] at he
    have hl := P.jdHline (E7A7OriginalSelfTwistsR44.minus P.jdSigma P.jdHminus)
    change P.jdJ.quotientLine (-1) P.jdHminus =
      P.jdLineEquiv (E7A7OriginalSelfTwistsR44.minus P.jdSigma P.jdHminus) at hl
    rw [hl] at he
    exact he
  hodd := P.jdHodd
  EN := P.EN
  hocc := P.hInto
  hcover := P.hFrom

def Matched (P : FamilySource N I tau) (chi : Irr N) : Prop :=
    ∃ X : CharacterExtensions (normal P.phi) (embedded P.phi chi.realization),
    ∃ Q : CyclotomicMatchedPairRealization N chi.realization (characterStabilizer chi),
      Q.pair.alpha.field = cyclotomicField (PrimeFieldMatrixCarrier.torusOrder P.p * P.p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      HEq Q.pair.upper ((P.hA.realise X.val.realization).representation) ∧
      Q.pair.lowerDimension = 1 ∧
      X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder P.p * 2 ^ P.a * P.p)

theorem matched (P : FamilySource N I tau) (chi : Irr N)
    (hchi : VirtualFiberProduct.pullbackIrr P.jdEmbedding.symm chi ∈ P.EN)
    (label : I) (hfixed : tau label = label)
    (hconstituent : Irr.LiesAbove P.jdM.subtype
      (Irr.ofOrdinary (chi.realization.pullbackOfEquiv P.jdEmbedding.symm))
      (P.jdJ.character (P.jdIota P.jdT * P.jdY) label)) :
    ∃ X : CharacterExtensions (normal P.phi) (embedded P.phi chi.realization),
    ∃ Q : CyclotomicMatchedPairRealization N chi.realization (characterStabilizer (Irr.ofOrdinary chi.realization)),
      Q.pair.alpha.field = cyclotomicField (PrimeFieldMatrixCarrier.torusOrder P.p * P.p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      HEq Q.pair.upper ((P.hA.realise X.val.realization).representation) ∧
      Q.pair.lowerDimension = 1 ∧
      X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder P.p * 2 ^ P.a * P.p) := by
  exact E7D4OriginalPairedMatchedR45.original_paired_matched
    P.iota P.basis P.p P.a P.m P.hp
    P.hodd P.hF P.hL P.hker P.hnoncomm P.hZ
    P.phi P.inc P.hinc P.Frob P.hphi P.hfixed
    P.k P.sigma P.hsigma P.jK P.hbase P.hFrob
    P.reg P.torusEmbed P.hTbase P.hUbase P.F0 P.hTFrob
    P.hLang0 P.pi P.hpi P.psi P.hquotient P.houter
    P.hquotientOrder chi.realization P.delta P.hm P.x P.z
    P.hdelta P.hz P.hz2 P.hFz P.hLang P.hform
    (P.hfactor chi.realization) P.hsquare P.hA P.hN P.hNormal P.hMiddle
    P.series P.s P.hparameterOrder P.hparameterDiv P.zeta P.hzeta
    (P.hSeries chi hchi) P.hSFT P.hpartition P.perm P.hperm P.Fbasis
    P.residue P.hpublished P.hCE P.jdIota P.jdSigma P.jdF
    P.jdHcentral P.jdT P.jdEps P.jdHeps P.jdHt P.jdY
    P.jdR P.jdHy4 P.jdHr P.jdHrF P.jdM P.jdJ
    P.jdWeyl P.jdHprojection P.jdFieldH P.jdFieldLabel P.jdHfieldCharacter P.jdFieldWeyl
    P.jdHfieldProjection tau P.jdHtau P.jdHJ P.jdHminus P.jdLineEquiv
    P.jdHline P.jdNorm P.jdHnorm P.jdHclass P.jdNw P.jdHnw
    P.jdHswap P.jdHcomponent P.jdHodd P.jdEmbedding label hfixed
    P.jdHfieldEmbedding P.jdHregularForm hconstituent

theorem fixed_matched (P : FamilySource N I tau) (chi : Irr N)
    (label : I) (hfixed : tau label = label)
    (hconstituent : Irr.LiesAbove P.jdM.subtype
      (VirtualFiberProduct.pullbackIrr P.jdEmbedding.symm chi)
      (P.jdJ.character (P.jdIota P.jdT * P.jdY) label)) : P.Matched chi := by
  have hm := P.hInto label _ hconstituent
  have he := P.matched chi hm label hfixed hconstituent
  rw [Irr.ofOrdinary_realization chi] at he
  exact he

open E7D4OriginalLabelActionR45 E7D4OriginalBranchCensusR46 E7A7OriginalFamilyR44

/-- Every character in the literal split paired part has the full actor
conclusion; its forty-character count uses the SAME family. -/
theorem original_split_paired40 (P : FamilySource N SplitLabel component) :
    Nat.card (originalSeries P.jdEmbedding (pairedSeries P.componentSource)) = 40 ∧
    ∀ chi ∈ originalSeries P.jdEmbedding (pairedSeries P.componentSource), P.Matched chi := by
  refine ⟨(original_split_partition_on_group P.componentSource P.jdEmbedding).2.2.1, ?_⟩
  rintro chi ⟨i,hi⟩
  exact P.fixed_matched chi (pairedLabel i) (paired_fixed i) hi

/-- All forty characters in the twisted form have the paired full-actor
conclusion; each original label is fixed by the actual component. -/
theorem original_twisted_paired40 (P : FamilySource N TwistedLabel id) :
    Nat.card (originalSeries P.jdEmbedding P.EN) = 40 ∧
    ∀ chi ∈ originalSeries P.jdEmbedding P.EN, P.Matched chi := by
  refine ⟨(Nat.card_congr (seriesEquiv P.jdEmbedding P.EN)).trans
    (E7D4OriginalSeriesCensusR45.original_twisted40 P.componentSource).1, ?_⟩
  intro chi hchi
  obtain ⟨label,hi⟩ := P.hFrom _ hchi
  exact P.fixed_matched chi label rfl hi

end FamilySource
end Feit.E7D4OriginalFamilyInputsR46
