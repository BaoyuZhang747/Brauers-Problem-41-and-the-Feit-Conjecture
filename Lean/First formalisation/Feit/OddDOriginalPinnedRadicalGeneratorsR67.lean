import Feit.OddDOriginalPinnedFiniteCorrectionsR67
import Feit.OddDOriginalSpinRadicalGroupR67
import Feit.OddDOriginalFixedVolumeLowerR59

/-! Original corrected pinned generators on the SAME radical and GIVEN theta.
Only the natural-cover kernel is central of exponent two; geometric SO lifting
is applied after determinant-one correction. No rational Spin surjectivity is used.
Regular-G representative identification and the full actor remain separate.
WORK source: not natively accepted; its strict own is being authored. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.OddDOriginalPinnedRadicalGeneratorsR67
open CenteredJordanSumR2 OddDOriginalOrthogonalOddChainsR58
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalGroupR67
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalPinnedCoordinateMapsR67 OddDOriginalPinnedFiniteCorrectionsR67
open OddDOriginalCanonicalMatrixGeneratorsR67
open MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3

local macro "cachedRatioGram" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalPinnedFiniteCorrectionsR67
    `Feit.OddDOriginalPinnedFiniteCorrectionsR67.ratio_gram)).raw⟩

private theorem natural_kernel_transport
    {H H0 A : Type*} [Group H] [Group H0] [Group A]
    (ePin : H ≃* H0) (pi0 : H0 →* A) (piK : H →* A) (C : A)
    (hCover : ∀ h, piK h = C⁻¹ * pi0 (ePin h) * C)
    (hKernel : ∀ h, pi0 h = 1 → h ∈ Subgroup.center H0 ∧ h ^ 2 = 1)
    (h : H) (hh : piK h = 1) : h ∈ Subgroup.center H ∧ h ^ 2 = 1 := by
  have he : C⁻¹ * pi0 (ePin h) * C = 1 := (hCover h).symm.trans hh
  have hp0 : pi0 (ePin h) = 1 := by
    calc
      _ = C * (C⁻¹ * pi0 (ePin h) * C) * C⁻¹ := by group
      _ = 1 := by rw [he]; group
  obtain ⟨hz,h2⟩ := hKernel (ePin h) hp0
  constructor
  · rw [Subgroup.mem_center_iff]
    intro g
    apply ePin.injective
    simpa only [map_mul] using (Subgroup.mem_center_iff.mp hz (ePin g))
  · apply ePin.injective
    simpa only [map_pow, map_one] using h2

private theorem odd_kernel_unique
    {H A : Type*} [Group H] [Group A] (pi : H →* A)
    (hKernel : ∀ h, pi h = 1 → h ∈ Subgroup.center H ∧ h ^ 2 = 1)
    (p : ℕ) (hp : Odd p) (x y : H) (a b : ℕ)
    (hx : x ^ (p ^ a) = 1) (hy : y ^ (p ^ b) = 1) (hpi : pi x = pi y) :
    x = y := by
  have hxM : x ^ (p ^ (a+b)) = 1 := by
    rw [pow_add, pow_mul, hx, one_pow]
  have hyM : y ^ (p ^ (a+b)) = 1 := by
    rw [Nat.add_comm a b, pow_add, pow_mul, hy, one_pow]
  let delta := x * y⁻¹
  obtain ⟨hcentral,h2⟩ := hKernel delta (by
    dsimp [delta]
    rw [map_mul, map_inv, hpi, mul_inv_cancel])
  have hcomm : Commute delta y := (Subgroup.mem_center_iff.mp hcentral y).symm
  have hxy : x = delta*y := by dsimp [delta]; group
  have hdM : delta ^ (p ^ (a+b)) = 1 := by
    calc
      _ = delta ^ (p ^ (a+b)) * y ^ (p ^ (a+b)) := by rw [hyM, mul_one]
      _ = (delta*y) ^ (p ^ (a+b)) := (hcomm.mul_pow _).symm
      _ = x ^ (p ^ (a+b)) := by rw [← hxy]
      _ = 1 := hxM
  obtain ⟨t,ht⟩ := exists_pow_eq_pow_two_mul hdM (hp.pow : Odd (p ^ (a+b))) 1
  have hd : delta = 1 := by
    simpa only [pow_one, pow_mul, h2, one_pow] using ht
  exact mul_inv_eq_one.mp hd

private theorem conjugation_commutes_of_central_defect
    {H : Type*} [Group H] (FH : H →* H) (h : H)
    (hz : FH h * h⁻¹ ∈ Subgroup.center H) (x : H) :
    FH (h*x*h⁻¹) = h * FH x * h⁻¹ := by
  let z := FH h * h⁻¹
  have hF : FH h = z*h := by dsimp [z]; group
  have hc : (h*FH x*h⁻¹)*z = z*(h*FH x*h⁻¹) :=
    Subgroup.mem_center_iff.mp hz _
  rw [map_mul, map_mul, map_inv, hF]
  calc
    _ = z * (h*FH x*h⁻¹) * z⁻¹ := by group
    _ = (h*FH x*h⁻¹) * z * z⁻¹ := by rw [← hc]
    _ = h*FH x*h⁻¹ := by group

private theorem finite_isometry_lift
    {I F K H H0 : Type*} [Fintype I] [DecidableEq I]
    [Field F] [Field K] [Group H] [Group H0]
    (emb : F →+* K) (ePin : H ≃* H0)
    (pi0 : H0 →* (Matrix I I K)ˣ) (piK : H →* (Matrix I I K)ˣ)
    (C : (Matrix I I K)ˣ) (B : Matrix I I F) (B0 : Matrix I I K)
    (hCover : ∀ h, piK h = C⁻¹ * pi0 (ePin h) * C)
    (hGram : B.map emb = C.val.transpose * B0 * C.val)
    (hOnto : ∀ M : (Matrix I I K)ˣ,
      M.val.transpose * B0 * M.val = B0 → Matrix.det M.val = 1 →
        ∃ h, pi0 h = M)
    (R : (Matrix I I F)ˣ)
    (hR : R.val.transpose * B * R.val = B) (hdet : Matrix.det R.val = 1) :
    ∃ h : H, piK h = unitEmbedding emb R := by
  let RK := unitEmbedding emb R
  have hRK : RK.val.transpose * B.map emb * RK.val = B.map emb := by
    simpa only [RK, unitEmbedding_val, Matrix.map_mul, Matrix.transpose_map] using
      congrArg (fun M : Matrix I I F => M.map emb) hR
  have hCR : (C*RK).val.transpose * B0 * (C*RK).val =
      C.val.transpose * B0 * C.val := by
    change (C.val*RK.val).transpose * B0 * (C.val*RK.val) = _
    rw [Matrix.transpose_mul]
    calc
      _ = RK.val.transpose * (C.val.transpose * B0 * C.val) * RK.val := by
        noncomm_ring
      _ = C.val.transpose * B0 * C.val := by rw [← hGram]; exact hRK
  have hMGram := cachedRatioGram B0 (C*RK) C hCR
  have hRKdet : Matrix.det RK.val = 1 := by
    change Matrix.det (emb.mapMatrix R.val) = 1
    rw [← emb.map_det, hdet, map_one]
  have hMdet : Matrix.det ((C*RK)*C⁻¹).val = 1 := by
    change Matrix.det (C.val * RK.val * (C⁻¹).val) = 1
    exact (Matrix.det_units_conj C RK.val).trans hRKdet
  obtain ⟨h0,hh0⟩ := hOnto ((C*RK)*C⁻¹) hMGram hMdet
  refine ⟨ePin.symm h0, ?_⟩
  rw [hCover, ePin.apply_symm_apply, hh0]
  change C⁻¹ * ((C*RK)*C⁻¹) * C = RK
  group

private theorem finite_lift_central_defect
    {I F K H : Type*} [Fintype I] [DecidableEq I]
    [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    [Group H] (FH : H →* H) (piK : H →* (Matrix I I K)ˣ)
    (hKernel : ∀ h, piK h = 1 → h ∈ Subgroup.center H ∧ h ^ 2 = 1)
    (hF : ∀ h, piK (FH h) = coefficients (qFrobeniusEquiv F K) (piK h))
    (R : (Matrix I I F)ˣ) (h : H) (hh : piK h = unitEmbedding (algebraMap F K) R) :
    FH h * h⁻¹ ∈ Subgroup.center H := by
  apply (hKernel _ ?_).1
  have hfixed : coefficients (qFrobeniusEquiv F K)
      (unitEmbedding (algebraMap F K) R) = unitEmbedding (algebraMap F K) R :=
    (fixed_iff_exists_unit (algebraMap F K) (qFrobeniusEquiv F K)
      (qFrobeniusEquiv_apply F K) _).mpr ⟨R,rfl⟩
  rw [map_mul, map_inv, hF, hh, hfixed, mul_inv_cancel]


section OriginalRadical
variable {S F K H N : Type*} [Fintype S] [DecidableEq S]
  [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  [Group H] [Group N]
  (lengths : S → ℕ) (a : S → F) (ha : ∀ s, a s ≠ 0)
  (hodd : ∀ s, Odd (lengths s)) (FH : H →* H) (Pbar Ubar : Subgroup H)
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := F) lengths)ˣ)
  (r : ℕ) (x : Fin r → K → H)
  (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ) (c : Fin r → K)
  (hroot : OriginalRootInput lengths a ha hodd FH Pbar Ubar piK piF r x y c)
  (p : ℕ) [Fact p.Prime] [CharP F p] (hp : Odd p)

local notation "rU" => radicalMap lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot
local notation "rE" => MulEquiv.ofBijective rU
  (radicalMap_bijective lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot)

include hp in
private theorem radical_intertwining
    (eN : fixedSpin FH ≃* N) (alpha : MulAut N)
    (beta : MulAut (positiveOrthogonal lengths a ha hodd))
    (hKernel : ∀ h, piK h = 1 → h ∈ Subgroup.center H ∧ h ^ 2 = 1)
    (hMatrix : ∀ u : originalU FH Ubar,
      piK (eN.symm (alpha (eN u.val))).val =
        unitEmbedding (algebraMap F K) (beta (rU u)).val) :
    let betaU : MulAut (originalU FH Ubar) := ((rE).trans beta).trans (rE).symm
    ∀ u, (eN.symm (alpha (eN u.val))).val = (betaU u).val.val := by
  intro betaU u
  have hpU := originalU_isPGroup lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot p
  obtain ⟨i,hi⟩ := hpU u
  obtain ⟨j,hj⟩ := hpU (betaU u)
  have hiH : (eN.symm (alpha (eN u.val))).val ^ (p ^ i) = 1 := by
    have he := congrArg (fun v : originalU FH Ubar =>
      (eN.symm (alpha (eN v.val))).val) hi
    simpa only [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one] using he
  have hjH : (betaU u).val.val ^ (p ^ j) = 1 := by
    have he := congrArg (fun v : originalU FH Ubar => v.val.val) hj
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using he
  apply odd_kernel_unique piK hKernel p hp _ _ i j hiH hjH
  have hr : rU (betaU u) = beta (rU u) := by
    change rE ((rE).symm (beta (rE u))) = beta (rE u)
    exact (rE).apply_symm_apply _
  calc
    _ = unitEmbedding (algebraMap F K) (beta (rU u)).val := hMatrix u
    _ = unitEmbedding (algebraMap F K) (rU (betaU u)).val := by rw [hr]
    _ = piK (betaU u).val.val := by
      change unitEmbedding (algebraMap F K) (piF (betaU u).val) = _
      exact hroot.rational_square _

private theorem radical_theta_invariant [Algebra (ZMod p) F]
    (psi : AddChar (ZMod p) ℂ)
    (beta : MulAut (positiveOrthogonal lengths a ha hodd))
    (hBeta : ∀ v, OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd
      (beta v) = OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd v) :
    let betaU : MulAut (originalU FH Ubar) := ((rE).trans beta).trans (rE).symm
    ∀ u, OddDOriginalSpinRadicalThetaR58.theta lengths a ha hodd FH Pbar Ubar piK piF
      r x y c hroot p psi (betaU u) =
        OddDOriginalSpinRadicalThetaR58.theta lengths a ha hodd FH Pbar Ubar piK piF
          r x y c hroot p psi u := by
  intro betaU u
  have hr : rU (betaU u) = beta (rU u) := by
    change rE ((rE).symm (beta (rE u))) = beta (rE u)
    exact (rE).apply_symm_apply _
  change OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd (rU (betaU u)) = _
  rw [hr]
  exact hBeta (rU u)
end OriginalRadical


section MatrixActionValues
variable {S F K : Type*} [Fintype S] [DecidableEq S]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (lengths : S → ℕ) (a : S → F) (ha : ∀ s, a s ≠ 0)
  (hodd : ∀ s, Odd (lengths s))

private theorem prime_action_units (hp : Odd p)
    (u : positiveOrthogonal lengths a ha hodd) :
    (primeAction lengths p hp a ha hodd u).val =
      primeCorrection lengths p a ha *
        coefficients (primeCoefficient (F := F) p).toRingEquiv u.val *
          (primeCorrection lengths p a ha)⁻¹ := by
  apply Units.ext
  simpa only [Units.val_mul, coefficients_val, Units.inv_eq_val_inv,
    AlgEquiv.coe_ringEquiv] using primeAction_val lengths p hp a ha hodd u

private theorem graph_action_units (s0 : S)
    (u : positiveOrthogonal lengths a ha hodd) :
    (graphAction lengths a ha hodd s0 u).val =
      graphCorrection (F := F) lengths s0 * u.val *
        (graphCorrection (F := F) lengths s0)⁻¹ := by
  apply Units.ext
  simpa only [Units.val_mul, Units.inv_eq_val_inv] using
    graphAction_val lengths a ha hodd s0 u

private theorem prime_embedding (sigmaP : K ≃+* K)
    (hSigmaP : ∀ x, sigmaP x = x ^ p) (u : (ChainMatrix (F := F) lengths)ˣ) :
    coefficients sigmaP (unitEmbedding (algebraMap F K) u) =
      unitEmbedding (algebraMap F K)
        (coefficients (primeCoefficient (F := F) p).toRingEquiv u) := by
  apply Units.ext
  ext i j
  change sigmaP (algebraMap F K (u.val i j)) =
    algebraMap F K (primeCoefficient (F := F) p (u.val i j))
  rw [hSigmaP, primeCoefficient_apply, map_pow]
end MatrixActionValues

local macro "cachedBaseSurjective" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalFixedVolumeLowerR59
    `Feit.OddDOriginalFixedVolumeLowerR59.base_surjective)).raw⟩

private theorem transfer_actual_pair
    {H T G : Type} [Group H] [CommGroup T] [Group G]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (N : Subgroup G)
    (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
    (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
    (hj : Function.Injective j) (Uin : Subgroup N) (Ubar : Subgroup H)
    (hU : Uin = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
    (alpha : MulAut N) (beta0 : MulAut (originalU FH Ubar))
    (hAmbient : ∀ u : originalU FH Ubar,
      spinEquivN j FH FT FZ hFZ hjF N model hN hj (beta0 u).val =
        alpha (spinEquivN j FH FT FZ hFZ hjF N model hN hj u.val))
    (thetaN : Irr Uin) (theta0 : originalU FH Ubar → ℂ)
    (hTheta : ∀ u, thetaN (baseRadicalMap j FH FT FZ hFZ hjF N model hN Uin Ubar hU u) = theta0 u)
    (hBeta : ∀ u, theta0 (beta0 u) = theta0 u) :
    ∃ beta : MulAut Uin,
      (∀ u : Uin, (beta u).val = alpha u.val) ∧
      (∀ u : Uin, thetaN (beta u) = thetaN u) := by
  let f := baseRadicalMap j FH FT FZ hFZ hjF N model hN Uin Ubar hU
  have hfI : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    apply (spinIntoN_bijective j FH FT FZ hFZ hjF N model hN hj).1
    exact congrArg Subtype.val he
  have hfS : Function.Surjective f :=
    cachedBaseSurjective j FH FT FZ hFZ hjF N model hN Uin Ubar hU
  let eB := MulEquiv.ofBijective f ⟨hfI,hfS⟩
  let beta : MulAut Uin := (eB.symm.trans beta0).trans eB
  refine ⟨beta,?_,?_⟩
  · intro u
    obtain ⟨v,rfl⟩ := eB.surjective u
    change (f (beta0 (eB.symm (eB v)))).val = alpha (f v).val
    rw [eB.symm_apply_apply]
    exact hAmbient v
  · intro u
    obtain ⟨v,rfl⟩ := eB.surjective u
    change thetaN (f (beta0 (eB.symm (eB v)))) = thetaN (f v)
    rw [eB.symm_apply_apply]
    change thetaN (baseRadicalMap j FH FT FZ hFZ hjF N model hN Uin Ubar hU (beta0 v)) =
      thetaN (baseRadicalMap j FH FT FZ hFZ hjF N model hN Uin Ubar hU v)
    rw [hTheta,hTheta]
    exact hBeta v


private theorem actual_pair_from_matrix
    {H T G : Type} [Group H] [CommGroup T] [Group G]
    {S F K : Type*} [Fintype S] [DecidableEq S]
    [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (hp : Odd p)
    (lengths : S → ℕ) (a : S → F) (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s))
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (N : Subgroup G)
    (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
    (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
    (hj : Function.Injective j) (Pbar Ubar : Subgroup H)
    (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
    (piF : fixedSpin FH →* (ChainMatrix (F := F) lengths)ˣ)
    (r : ℕ) (x : Fin r → K → H)
    (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ) (c : Fin r → K)
    (hroot : OriginalRootInput lengths a ha hodd FH Pbar Ubar piK piF r x y c)
    (Uin : Subgroup N)
    (hU : Uin = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
    (thetaN : Irr Uin) (psi : AddChar (ZMod p) ℂ) (htwo : (2 : F) ≠ 0)
    (Xmatrix : ChainMatrix (F := F) lengths)
    (hX : Xmatrix = shiftOperator lengths F)
    (hformula : ∀ u : originalU FH Ubar,
      thetaN (baseRadicalMap j FH FT FZ hFZ hjF N model hN Uin Ubar hU u) =
        psi (Algebra.trace (ZMod p) F (Matrix.trace
          (Xmatrix * AllCharacteristicCayleyR2.cayley (2 : F)⁻¹ (2 : F)⁻¹
            (piF u.val).val))))
    (hKernel : ∀ h, piK h = 1 → h ∈ Subgroup.center H ∧ h ^ 2 = 1)
    (alpha : MulAut N) (beta : MulAut (positiveOrthogonal lengths a ha hodd))
    (hMatrix : ∀ u : originalU FH Ubar,
      piK ((spinEquivN j FH FT FZ hFZ hjF N model hN hj).symm
        (alpha (spinEquivN j FH FT FZ hFZ hjF N model hN hj u.val))).val =
          unitEmbedding (algebraMap F K)
            (beta (radicalMap lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot u)).val)
    (hBeta : ∀ v, OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd
      (beta v) = OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd v) :
    ∃ betaIN : MulAut Uin,
      (∀ u : Uin, (betaIN u).val = alpha u.val) ∧
      (∀ u : Uin, thetaN (betaIN u) = thetaN u) := by
  letI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  let eN := spinEquivN j FH FT FZ hFZ hjF N model hN hj
  let rU := radicalMap lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot
  let rE := MulEquiv.ofBijective rU
    (radicalMap_bijective lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot)
  let beta0 : MulAut (originalU FH Ubar) := (rE.trans beta).trans rE.symm
  have hinter := radical_intertwining lengths a ha hodd FH Pbar Ubar piK piF r x y c
    hroot p hp eN alpha beta hKernel hMatrix
  have hAmbient : ∀ u : originalU FH Ubar,
      eN (beta0 u).val = alpha (eN u.val) := by
    intro u
    apply eN.symm.injective
    apply Subtype.ext
    exact (congrArg (fun z : fixedSpin FH => z.val)
      (eN.symm_apply_apply (beta0 u).val)).trans (hinter u).symm
  have hTheta : ∀ u : originalU FH Ubar,
      thetaN (baseRadicalMap j FH FT FZ hFZ hjF N model hN Uin Ubar hU u) =
        (OddDOriginalSpinRadicalThetaR58.theta lengths a ha hodd FH Pbar Ubar piK piF
          r x y c hroot p psi u : ℂ) := by
    intro u
    exact (hformula u).trans
      (OddDOriginalSpinRadicalThetaR58.theta_apply lengths a ha hodd FH Pbar Ubar
        piK piF r x y c hroot p psi htwo Xmatrix hX u).symm
  have hThetaBeta := radical_theta_invariant lengths a ha hodd FH Pbar Ubar piK piF
    r x y c hroot p psi beta hBeta
  exact transfer_actual_pair j FH FT FZ hFZ hjF N model hN hj Uin Ubar hU
    alpha beta0 hAmbient thetaN
    (fun u => (OddDOriginalSpinRadicalThetaR58.theta lengths a ha hodd FH Pbar Ubar
      piK piF r x y c hroot p psi u : ℂ)) hTheta
    (fun u => congrArg (fun z : ℂˣ => (z : ℂ)) (hThetaBeta u))

private def correctedAction
    {H N : Type*} [Group H] [Group N]
    (FH : H →* H) (eN : fixedSpin FH ≃* N)
    (h : H) (hz : FH h * h⁻¹ ∈ Subgroup.center H) (alpha : MulAut N) : MulAut N :=
  ((eN.symm.trans (fixedRestriction FH (MulAut.conj h) (by
    intro x
    simpa only [MulAut.conj_apply] using
      conjugation_commutes_of_central_defect FH h hz x))).trans eN) * alpha

private theorem correctedAction_val
    {H N : Type*} [Group H] [Group N]
    (FH : H →* H) (eN : fixedSpin FH ≃* N)
    (h : H) (hz : FH h * h⁻¹ ∈ Subgroup.center H) (alpha : MulAut N) (v : N) :
    (eN.symm (correctedAction FH eN h hz alpha v)).val =
      h * (eN.symm (alpha v)).val * h⁻¹ := by
  let cH : MulAut (fixedSpin FH) := fixedRestriction FH (MulAut.conj h) (by
    intro x
    simpa only [MulAut.conj_apply] using
      conjugation_commutes_of_central_defect FH h hz x)
  change (eN.symm (eN (cH (eN.symm (alpha v))))).val = _
  exact (congrArg (fun z : fixedSpin FH => z.val)
    (eN.symm_apply_apply (cH (eN.symm (alpha v))))).trans rfl

section Original
variable {S F K : Type*} {H : Type} {H0 : Type*} {T G : Type} [Fintype S] [DecidableEq S]
  [Field F] [Finite F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  [hAlgClosed : IsAlgClosed K] [Group H] [Group H0] [CommGroup T] [Group G]
  (p : ℕ) [hpPrime : Fact p.Prime] (hp : Odd p) [algebraPF : Algebra (ZMod p) F]
  [algebraPK : Algebra (ZMod p) K] [towerPFK : IsScalarTower (ZMod p) F K]
  (f n : ℕ) (hf : 0 < f) (hcard : Nat.card F = p ^ f) (hn : 5 ≤ n)
  (lengths : S → ℕ) (a : S → F) (ha : ∀ s, a s ≠ 0)
  (hodd : ∀ s, Odd (lengths s)) (hdim : Fintype.card (Index lengths) = 2*n)
  (sigmaP : K ≃+* K) (hSigmaP : ∀ x, sigmaP x = x ^ p)
  (phi0 gamma0 : MulAut H0) (hcomm : Commute phi0 gamma0)
  (hgamma2 : gamma0 ^ 2 = 1) (e : Bool)
  (pi0 : H0 →* (ChainMatrix (F := K) lengths)ˣ)
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (ePin : H ≃* H0) (C Q : (ChainMatrix (F := K) lengths)ˣ)
  (B0 : ChainMatrix (F := K) lengths)
  (hPhi0 : ∀ h, pi0 (phi0 h) = coefficients sigmaP (pi0 h))
  (hGamma0 : ∀ h, pi0 (gamma0 h) = Q * pi0 h * Q⁻¹)
  (hCover : ∀ h, piK h = C⁻¹ * pi0 (ePin h) * C)
  (hGram : (gram lengths a).map (algebraMap F K) = C.val.transpose * B0 * C.val)
  (hB0 : B0.map sigmaP = B0)
  (hQGram : Q.val.transpose * B0 * Q.val = B0)
  (hQdet : Matrix.det Q.val = -1) (hQ2 : Q ^ 2 = 1)
  (hQPrime : coefficients sigmaP Q = Q)
  (hBasis : coefficients (qFrobeniusEquiv F K) C = Q ^ e.toNat * C)
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
  (hPinnedF : ∀ h, ePin (FH h) = (phi0 ^ f * gamma0 ^ e.toNat) (ePin h))
  (N : Subgroup G)
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
  (hj : Function.Injective j)

variable
  (hKernel : ∀ h, pi0 h = 1 → h ∈ Subgroup.center H0 ∧ h ^ 2 = 1)
  (hOnto : ∀ M : (ChainMatrix (F := K) lengths)ˣ,
    M.val.transpose * B0 * M.val = B0 → Matrix.det M.val = 1 → ∃ h, pi0 h = M)
  (Pbar Ubar : Subgroup H)
  (piF : fixedSpin FH →* (ChainMatrix (F := F) lengths)ˣ)
  (r : ℕ) (x : Fin r → K → H)
  (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ) (c : Fin r → K)
  (hroot : OriginalRootInput lengths a ha hodd FH Pbar Ubar piK piF r x y c)
  (Uin : Subgroup N)
  (hU : Uin = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
  (thetaN : Irr Uin) (psi : AddChar (ZMod p) ℂ) (htwo : (2 : F) ≠ 0)
  (Xmatrix : ChainMatrix (F := F) lengths)
  (hX : Xmatrix = shiftOperator lengths F)
  (hformula : ∀ u : originalU FH Ubar,
    thetaN (baseRadicalMap j FH FT FZ hFZ hjF N model hN Uin Ubar hU u) =
      psi (Algebra.trace (ZMod p) F (Matrix.trace
        (Xmatrix * AllCharacteristicCayleyR2.cayley (2 : F)⁻¹ (2 : F)⁻¹
          (piF u.val).val))))

include hAlgClosed hpPrime algebraPF algebraPK towerPFK hp hf hn ha hodd hdim
  hgamma2 hQ2 hcard hSigmaP hcomm hPhi0 hGamma0 hCover hGram hB0 hQGram hQdet
  hQPrime hBasis hPinnedF hKernel hOnto hroot htwo hX hformula in
/-- SAME original corrected prime/graph actions stabilize the literal radical and its GIVEN theta. -/
theorem original_radical_generators :
    let eN := spinEquivN j FH FT FZ hFZ hjF N model hN hj
    ∃ EP EG : (ChainMatrix (F := F) lengths)ˣ, ∃ Phi Gamma : MulAut N,
      (unitEmbedding (algebraMap F K) EP = primeTransporter C sigmaP ∧
      unitEmbedding (algebraMap F K) EG = graphTransporter C Q ∧
      (primeTransporter C sigmaP).val.transpose *
          (gram lengths a).map (algebraMap F K) * (primeTransporter C sigmaP).val =
        ((gram lengths a).map (algebraMap F K)).map sigmaP ∧
      (graphTransporter C Q).val.transpose *
          (gram lengths a).map (algebraMap F K) * (graphTransporter C Q).val =
        (gram lengths a).map (algebraMap F K) ∧
      Matrix.det (graphTransporter C Q).val = -1 ∧
      (∀ h : H, piK (pinnedPoint ePin phi0 h) =
        primeTransporter C sigmaP * coefficients sigmaP (piK h) *
          (primeTransporter C sigmaP)⁻¹) ∧
      (∀ h : H, piK (pinnedPoint ePin gamma0 h) =
        graphTransporter C Q * piK h * (graphTransporter C Q)⁻¹) ∧
      (∀ h : H, FH (pinnedPoint ePin phi0 h) = pinnedPoint ePin phi0 (FH h)) ∧
      (∀ h : H, FH (pinnedPoint ePin gamma0 h) = pinnedPoint ePin gamma0 (FH h)) ∧
      (∀ x : N, ePin ((eN.symm (Phi x)).val) = phi0 (ePin ((eN.symm x).val))) ∧
      (∀ x : N, ePin ((eN.symm (Gamma x)).val) = gamma0 (ePin ((eN.symm x).val))) ∧
      (∀ x : N, piK ((eN.symm (Phi x)).val) =
        unitEmbedding (algebraMap F K) EP *
          coefficients sigmaP (piK ((eN.symm x).val)) *
          (unitEmbedding (algebraMap F K) EP)⁻¹) ∧
      (∀ x : N, piK ((eN.symm (Gamma x)).val) =
        unitEmbedding (algebraMap F K) EG * piK ((eN.symm x).val) *
          (unitEmbedding (algebraMap F K) EG)⁻¹) ∧
      EP.val.transpose * gram lengths a * EP.val =
        (gram lengths a).map (primeCoefficient (F := F) p) ∧
      EG.val.transpose * gram lengths a * EG.val = gram lengths a ∧
      Matrix.det EG.val = -1 ∧
      (primeCorrection lengths p a ha * EP⁻¹).val.transpose * gram lengths a * (primeCorrection lengths p a ha * EP⁻¹).val = gram lengths a ∧
      (primeCorrection lengths p a ha * EP⁻¹) ∈ orthogonal lengths a ha hodd ∧
      Matrix.det (primeCorrection lengths p a ha * EP⁻¹).val ^ 2 = 1 ∧
      (Matrix.det (primeCorrection lengths p a ha * EP⁻¹).val = 1 ∨ Matrix.det (primeCorrection lengths p a ha * EP⁻¹).val = -1) ∧
      (∀ s0 : S,
        ((graphCorrection (F := F) lengths s0) * EG⁻¹).val.transpose * gram lengths a * ((graphCorrection (F := F) lengths s0) * EG⁻¹).val = gram lengths a ∧
        ((graphCorrection (F := F) lengths s0) * EG⁻¹) ∈ orthogonal lengths a ha hodd ∧
        Matrix.det ((graphCorrection (F := F) lengths s0) * EG⁻¹).val = 1 ∧
        (Matrix.det (primeCorrection lengths p a ha * EP⁻¹).val = -1 →
          ((graphCorrection (F := F) lengths s0) * (primeCorrection lengths p a ha * EP⁻¹)).val.transpose * gram lengths a * ((graphCorrection (F := F) lengths s0) * (primeCorrection lengths p a ha * EP⁻¹)).val = gram lengths a ∧
          ((graphCorrection (F := F) lengths s0) * (primeCorrection lengths p a ha * EP⁻¹)) ∈ orthogonal lengths a ha hodd ∧
          Matrix.det ((graphCorrection (F := F) lengths s0) * (primeCorrection lengths p a ha * EP⁻¹)).val = 1))) ∧
      ∀ s0 : S, ∃ RP : (ChainMatrix (F := F) lengths)ˣ,
        ((RP = primeCorrection lengths p a ha * EP⁻¹ ∧
            Matrix.det (primeCorrection lengths p a ha * EP⁻¹).val = 1) ∨
          (RP = graphCorrection (F := F) lengths s0 *
              (primeCorrection lengths p a ha * EP⁻¹) ∧
            Matrix.det (primeCorrection lengths p a ha * EP⁻¹).val = -1)) ∧
        ∃ hP hG : H,
          piK hP = unitEmbedding (algebraMap F K) RP ∧
          piK hG = unitEmbedding (algebraMap F K)
            (graphCorrection (F := F) lengths s0 * EG⁻¹) ∧
          FH hP * hP⁻¹ ∈ Subgroup.center H ∧
          FH hG * hG⁻¹ ∈ Subgroup.center H ∧
          ∃ AP AG : MulAut N, ∃ BP BG : MulAut Uin,
            (∀ v : N, (eN.symm (AP v)).val = hP * (eN.symm (Phi v)).val * hP⁻¹) ∧
            (∀ v : N, (eN.symm (AG v)).val = hG * (eN.symm (Gamma v)).val * hG⁻¹) ∧
            (∀ u : Uin, (BP u).val = AP u.val) ∧
            (∀ u : Uin, (BG u).val = AG u.val) ∧
            (∀ u : Uin, thetaN (BP u) = thetaN u) ∧
            (∀ u : Uin, thetaN (BG u) = thetaN u) := by
  classical
  intro eN
  obtain ⟨EP,EG,Phi,Gamma,hProps⟩ := original_finite_corrections
    (S := S) (F := F) (K := K) (H := H) (H0 := H0)
    (T := T) (G := G) (hAlgClosed := hAlgClosed) (p := p) (hpPrime := hpPrime)
    (hp := hp) (algebraPF := algebraPF) (algebraPK := algebraPK) (towerPFK := towerPFK) (f := f)
    (n := n) (hf := hf) (hcard := hcard) (hn := hn) (lengths := lengths)
    (a := a) (ha := ha) (hodd := hodd) (hdim := hdim) (sigmaP := sigmaP)
    (hSigmaP := hSigmaP) (phi0 := phi0) (gamma0 := gamma0) (hcomm := hcomm) (hgamma2 := hgamma2)
    (e := e) (pi0 := pi0) (piK := piK) (ePin := ePin) (C := C)
    (Q := Q) (B0 := B0) (hPhi0 := hPhi0) (hGamma0 := hGamma0) (hCover := hCover)
    (hGram := hGram) (hB0 := hB0) (hQGram := hQGram) (hQdet := hQdet) (hQ2 := hQ2)
    (hQPrime := hQPrime) (hBasis := hBasis) (j := j) (FH := FH) (FT := FT)
    (FZ := FZ) (hFZ := hFZ) (hjF := hjF) (hPinnedF := hPinnedF) (N := N)
    (model := model) (hN := hN) (hj := hj)
  have hAll := hProps
  rcases hProps with ⟨hEP,hEG,hPG,hGG,hGD,hPC,hGC,hPF,hGF,hPN,hGN,hPNC,hGNC,
    hEPGram,hEGGram,hEGDet,hKPGram,hKPMem,hKPSquare,hKPSign,hGraph⟩
  refine ⟨EP,EG,Phi,Gamma,hAll,?_⟩
  intro s0
  let KP := primeCorrection lengths p a ha * EP⁻¹
  let JG := graphCorrection (F := F) lengths s0
  let KG := JG * EG⁻¹
  let RP := if Matrix.det KP.val = 1 then KP else JG * KP
  obtain ⟨hKGGram,hKGMem,hKGDet,hNegative⟩ := hGraph s0
  have hRPGram : RP.val.transpose * gram lengths a * RP.val = gram lengths a := by
    by_cases hpos : Matrix.det KP.val = 1
    · simpa only [RP,if_pos hpos] using hKPGram
    · have hn : Matrix.det KP.val = -1 := hKPSign.resolve_left hpos
      simpa only [RP,if_neg hpos] using (hNegative hn).1
  have hRPDet : Matrix.det RP.val = 1 := by
    by_cases hpos : Matrix.det KP.val = 1
    · simpa only [RP,if_pos hpos] using hpos
    · have hn : Matrix.det KP.val = -1 := hKPSign.resolve_left hpos
      simpa only [RP,if_neg hpos] using (hNegative hn).2.2
  have hRPCase : (RP = KP ∧ Matrix.det KP.val = 1) ∨
      (RP = JG * KP ∧ Matrix.det KP.val = -1) := by
    by_cases hpos : Matrix.det KP.val = 1
    · exact Or.inl ⟨if_pos hpos,hpos⟩
    · exact Or.inr ⟨if_neg hpos,hKPSign.resolve_left hpos⟩
  obtain ⟨hP,hhP⟩ := finite_isometry_lift (algebraMap F K) ePin pi0 piK C
    (gram lengths a) B0 hCover hGram hOnto RP hRPGram hRPDet
  obtain ⟨hG,hhG⟩ := finite_isometry_lift (algebraMap F K) ePin pi0 piK C
    (gram lengths a) B0 hCover hGram hOnto KG hKGGram hKGDet
  have hKernelH : ∀ h, piK h = 1 → h ∈ Subgroup.center H ∧ h ^ 2 = 1 :=
    natural_kernel_transport ePin pi0 piK C hCover hKernel
  have hPz := finite_lift_central_defect FH piK hKernelH hroot.cover_F_square RP hP hhP
  have hGz := finite_lift_central_defect FH piK hKernelH hroot.cover_F_square KG hG hhG
  let AP := correctedAction FH eN hP hPz Phi
  let AG := correctedAction FH eN hG hGz Gamma
  have hAP : ∀ v : N, (eN.symm (AP v)).val = hP * (eN.symm (Phi v)).val * hP⁻¹ :=
    correctedAction_val FH eN hP hPz Phi
  have hAG : ∀ v : N, (eN.symm (AG v)).val = hG * (eN.symm (Gamma v)).val * hG⁻¹ :=
    correctedAction_val FH eN hG hGz Gamma
  let rU := radicalMap lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot
  let betaP : MulAut (positiveOrthogonal lengths a ha hodd) :=
    if Matrix.det KP.val = 1 then primeAction lengths p hp a ha hodd
    else graphAction lengths a ha hodd s0 * primeAction lengths p hp a ha hodd
  let betaG := graphAction lengths a ha hodd s0
  have hMatrixP : ∀ u : originalU FH Ubar,
      piK (eN.symm (AP (eN u.val))).val =
        unitEmbedding (algebraMap F K) (betaP (rU u)).val := by
    intro u
    have hPhi := hPNC (eN u.val)
    change piK (eN.symm (Phi (eN u.val))).val =
      unitEmbedding (algebraMap F K) EP *
        coefficients sigmaP (piK (eN.symm (eN u.val)).val) *
          (unitEmbedding (algebraMap F K) EP)⁻¹ at hPhi
    erw [eN.symm_apply_apply] at hPhi
    erw [hAP, map_mul, map_mul, map_inv, hhP, hPhi,
      ← hroot.rational_square u.val, prime_embedding p lengths sigmaP hSigmaP]
    have hFinite : RP *
        (EP * coefficients (primeCoefficient (F := F) p).toRingEquiv (piF u.val) * EP⁻¹) *
          RP⁻¹ = (betaP (rU u)).val := by
      by_cases hpos : Matrix.det KP.val = 1
      · change RP * (EP * coefficients (primeCoefficient (F := F) p).toRingEquiv
            (piF u.val) * EP⁻¹) * RP⁻¹ = _
        simp only [betaP,if_pos hpos,prime_action_units p lengths a ha hodd hp,RP,if_pos hpos]
        change KP * (EP * coefficients (primeCoefficient (F := F) p).toRingEquiv
          (piF u.val) * EP⁻¹) * KP⁻¹ =
            primeCorrection lengths p a ha *
              coefficients (primeCoefficient (F := F) p).toRingEquiv (piF u.val) *
                (primeCorrection lengths p a ha)⁻¹
        dsimp [KP]
        group
      · simp only [betaP,if_neg hpos,RP,if_neg hpos]
        change (JG * KP) *
          (EP * coefficients (primeCoefficient (F := F) p).toRingEquiv (piF u.val) * EP⁻¹) *
            (JG * KP)⁻¹ =
              (graphAction lengths a ha hodd s0
                (primeAction lengths p hp a ha hodd (rU u))).val
        rw [graph_action_units lengths a ha hodd s0,
          prime_action_units p lengths a ha hodd hp]
        change (JG * KP) *
          (EP * coefficients (primeCoefficient (F := F) p).toRingEquiv (piF u.val) * EP⁻¹) *
            (JG * KP)⁻¹ = JG *
              (primeCorrection lengths p a ha *
                coefficients (primeCoefficient (F := F) p).toRingEquiv (piF u.val) *
                  (primeCorrection lengths p a ha)⁻¹) * JG⁻¹
        dsimp [KP]
        group
    calc
      _ = unitEmbedding (algebraMap F K)
          (RP * (EP * coefficients (primeCoefficient (F := F) p).toRingEquiv
            (piF u.val) * EP⁻¹) * RP⁻¹) := by simp only [map_mul,map_inv]
      _ = _ := congrArg (unitEmbedding (algebraMap F K)) hFinite
  have hMatrixG : ∀ u : originalU FH Ubar,
      piK (eN.symm (AG (eN u.val))).val =
        unitEmbedding (algebraMap F K) (betaG (rU u)).val := by
    intro u
    have hGamma := hGNC (eN u.val)
    change piK (eN.symm (Gamma (eN u.val))).val =
      unitEmbedding (algebraMap F K) EG * piK (eN.symm (eN u.val)).val *
        (unitEmbedding (algebraMap F K) EG)⁻¹ at hGamma
    erw [eN.symm_apply_apply] at hGamma
    erw [hAG, map_mul, map_mul, map_inv, hhG, hGamma, ← hroot.rational_square u.val]
    have hFinite : KG * (EG * piF u.val * EG⁻¹) * KG⁻¹ = (betaG (rU u)).val := by
      change KG * (EG * piF u.val * EG⁻¹) * KG⁻¹ =
        (graphAction lengths a ha hodd s0 (rU u)).val
      rw [graph_action_units lengths a ha hodd s0]
      change KG * (EG * piF u.val * EG⁻¹) * KG⁻¹ = JG * piF u.val * JG⁻¹
      dsimp [KG]
      group
    calc
      _ = unitEmbedding (algebraMap F K) (KG * (EG * piF u.val * EG⁻¹) * KG⁻¹) := by
        simp only [map_mul,map_inv]
      _ = _ := congrArg (unitEmbedding (algebraMap F K)) hFinite
  have hBetaP : ∀ v, OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd
      (betaP v) = OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd v := by
    intro v
    by_cases hpos : Matrix.det KP.val = 1
    · simp only [betaP,if_pos hpos]
      exact primeAction_theta lengths p hp a ha hodd htwo psi v
    · simp only [betaP,if_neg hpos]
      exact (graphAction_theta lengths p a ha hodd htwo psi s0
        (primeAction lengths p hp a ha hodd v)).trans
          (primeAction_theta lengths p hp a ha hodd htwo psi v)
  have hBetaG : ∀ v, OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd
      (betaG v) = OddDOriginalPrescribedPrimeThetaR58.theta p lengths a psi ha hodd v :=
    graphAction_theta lengths p a ha hodd htwo psi s0
  obtain ⟨BP,hBP,hBPt⟩ := actual_pair_from_matrix p hp lengths a ha hodd j FH FT FZ
    hFZ hjF N model hN hj Pbar Ubar piK piF r x y c hroot Uin hU thetaN psi htwo
    Xmatrix hX hformula hKernelH AP betaP hMatrixP hBetaP
  obtain ⟨BG,hBG,hBGt⟩ := actual_pair_from_matrix p hp lengths a ha hodd j FH FT FZ
    hFZ hjF N model hN hj Pbar Ubar piK piF r x y c hroot Uin hU thetaN psi htwo
    Xmatrix hX hformula hKernelH AG betaG hMatrixG hBetaG
  exact ⟨RP,hRPCase,hP,hG,hhP,hhG,hPz,hGz,AP,AG,BP,BG,hAP,hAG,hBP,hBG,hBPt,hBGt⟩
end Original
end Feit.OddDOriginalPinnedRadicalGeneratorsR67
