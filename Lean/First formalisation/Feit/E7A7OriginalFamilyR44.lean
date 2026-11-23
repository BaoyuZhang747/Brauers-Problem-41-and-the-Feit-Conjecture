import Feit.E7A7OriginalConstituentMatchedR44
import Feit.E7A7OriginalSeriesR44

/-! The actual full 44-character A7 rational series, in either rational form.
The original occurrence/exhaustion source and scalar/Jordan data produce its
true 22×2 constituent census. For EACH original character the same selected
Jordan constituent supplies the named diagonal pair and hence the full-actor
matched conclusion, with the same actual upper model retained. No target
family bijection, pair trace, rationality, extension or matched conclusion is
assumed. The full source/model dictionaries and the second rational form
remain explicit applications of this theorem. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.E7A7OriginalFamilyR44
open Matrix NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44
open E7RationalOriginalCoverR44 E7OriginalProductLineR38 E7OriginalTorusLiftR38

section CharacterTransport
variable {N T : Type*} [Group N] [Group T] (e : N ≃* T) (B : Set (Irr T))

def originalSeries : Set (Irr N) := {chi | VirtualFiberProduct.pullbackIrr e.symm chi ∈ B}

def seriesEquiv : originalSeries e B ≃ B where
  toFun chi := ⟨VirtualFiberProduct.pullbackIrr e.symm chi.val, chi.property⟩
  invFun tau := ⟨VirtualFiberProduct.pullbackIrr e tau.val, by
    have he : VirtualFiberProduct.pullbackIrr e.symm (VirtualFiberProduct.pullbackIrr e tau.val) =
        tau.val := by
      apply Irr.ext
      intro t
      simp only [VirtualFiberProduct.pullbackIrr_apply, e.apply_symm_apply]
    change VirtualFiberProduct.pullbackIrr e.symm (VirtualFiberProduct.pullbackIrr e tau.val) ∈ B
    rw [he]
    exact tau.property⟩
  left_inv chi := by
    apply Subtype.ext
    apply Irr.ext
    intro n
    simp only [VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply]
  right_inv tau := by
    apply Subtype.ext
    apply Irr.ext
    intro t
    simp only [VirtualFiberProduct.pullbackIrr_apply, e.apply_symm_apply]

end CharacterTransport

variable {F L N : Type} [Field F] [Field L] [Algebra F L] [Group N] [Fintype N]
  (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)

theorem original_all44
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
    (delta : MulAut N) (hm : Odd m) (x : G) (z : N)
    (hdelta : ∀ n, inc (delta n) = x * inc n * x⁻¹)
    (hz : inc z ∈ Subgroup.center G) (hz2 : (inc z) ^ 2 = 1)
    (hFz : Frob (inc z) = inc z) (hLang : x⁻¹ * Frob^[2 ^ a * m] x = inc z)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (hfactor : ∀ rho : OrdinaryIrreducibleCharacter N,
      E7DiagonalPairFieldActorR44.DiagonalFieldFactorization phi delta rho)
    (hsquare : ∃ n : N, delta * delta = MulAut.conj n)
    (hA : BrauerRealisationInput (Ambient phi)) (hN : BrauerRealisationInput N)
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {D : Type} [Group D] (series : D → Set (Irr (normal phi))) (s : D)
    (hparameterOrder : orderOf s = 2)
    (hparameterDiv : 2 ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 2)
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
    (embedding : N ≃* M)
    (hfieldEmbedding : ∀ n : N, fieldH (embedding n : H) = (embedding (phi n) : H))
    (hscalarOdd : (-1 : Kdual) ≠ 1) (hminusDual : sigmaDual (-1) = -1)
    (lineEquiv : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1 ≃* (H ⧸ M →* ℂˣ))
    (hline : ∀ c : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1,
      J.quotientLine c.val c.property = lineEquiv c)
    (normDual : Ddual →* Kdualˣ) (hnormDual : ∀ c, normDual (iotaDual c) = c ^ 2)
    (hclass : ∀ c : EndomorphismFixedPeriodR11.fixed sigmaDual.toMonoidHom 1,
      ∀ i j : PartitionJordanStringsR3.PartitionOf 8,
      (J.character (iotaDual tauDual * y) i).twist
        ((lineEquiv c).comp (QuotientGroup.mk' M)) = J.character (iotaDual tauDual * y) j →
        ∃ g : Ddual, g * (iotaDual c.val * (iotaDual tauDual * y)) * g⁻¹ = iotaDual tauDual * y)
    (hswap : inverter * (iotaDual tauDual * y) * inverter⁻¹ =
      iotaDual (-1) * (iotaDual tauDual * y))
    [IsCyclic (H ⧸ M)]
    (hregularForm : ∀ g : H, ∃ n : M,
      MulAut.conjNormal g = MulAut.conj n ∨
        MulAut.conjNormal g = MulAut.conj n * MulAut.congr embedding delta)
    (hJ : Function.Injective (J.character (iotaDual tauDual * y)))
    (EN : Set (Irr M))
    (hocc : ∀ i chi, Irr.LiesAbove M.subtype chi (J.character (iotaDual tauDual * y) i) → chi ∈ EN)
    (hcover : ∀ chi ∈ EN, ∃ i, Irr.LiesAbove M.subtype chi (J.character (iotaDual tauDual * y) i))
    (hoccNormal : ∀ chi : Irr N, VirtualFiberProduct.pullbackIrr embedding.symm chi ∈ EN →
      embedded phi chi.realization ∈ series s) :
    Nat.card (originalSeries embedding EN) = 44 ∧
      ∀ chi : originalSeries embedding EN,
      ∃ X : CharacterExtensions (normal phi) (embedded phi chi.val.realization),
      ∃ Q : CyclotomicMatchedPairRealization N chi.val.realization (characterStabilizer chi.val),
        Q.pair.alpha.field = cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * p) ∧
        Q.pair.upperDimension = X.val.realization.degree ∧
        HEq Q.pair.upper ((hA.realise X.val.realization).representation) ∧
        Q.pair.lowerDimension = 1 ∧
        X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * 2 ^ a * p) := by
  obtain ⟨hcard, labels, hlabels⟩ := E7A7OriginalSeriesR44.original_series
    iotaDual sigmaDual Fdual (iotaDual tauDual * y) M J hJ hminusDual
    lineEquiv hline normDual hnormDual hclass inverter hinverterF hswap hscalarOdd EN hocc hcover
  refine ⟨(Nat.card_congr (seriesEquiv embedding EN)).trans hcard, ?_⟩
  intro chi
  obtain ⟨label, hconstituent⟩ := hcover
    (VirtualFiberProduct.pullbackIrr embedding.symm chi.val) chi.property
  have hresult := E7A7OriginalConstituentMatchedR44.original_constituent_matched iota basis
    p a m hp hodd hF hL hker hnoncomm hZ phi inc hinc Frob hphi hfixed
    k sigma hsigma jK hbase hFrob reg torusEmbed hTbase hUbase F0 hTFrob hLang0
    pi hpi psi hquotient houter hquotientOrder chi.val.realization delta hm x z hdelta hz hz2 hFz hLang
    hform (hfactor chi.val.realization) hsquare hA hN hNormal hMiddle
    series s hparameterOrder hparameterDiv zeta hzeta (hoccNormal chi.val chi.property) hSFT
    hpartition perm hperm Fbasis residue hpublished hCE
    iotaDual sigmaDual Fdual hcentralDual tauDual epsDual hepsDual htauDual
    y inverter hy4 hinverter hinverterF M J fieldH fieldLabel hfieldCharacter
    cover hres weylCharacter R scale shift hformula fieldV weyl hshift
    hfieldUnipotent hfieldR embedding label hfieldEmbedding hscalarOdd hminusDual
    lineEquiv hline normDual hnormDual (fun c hc => hclass c label label hc) hswap
    hregularForm hconstituent
  rw [Irr.ofOrdinary_realization chi.val] at hresult
  exact hresult

end Feit.E7A7OriginalFamilyR44
