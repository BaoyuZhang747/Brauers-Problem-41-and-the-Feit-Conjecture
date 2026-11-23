import Feit.OddDOriginalPinnedRadicalGeneratorsR67
import Feit.OddDOriginalY1CaseARegularLiftR67

/-! Actual rational regular-group representatives of the SAME corrected
prime/graph actions. The cached original torus Lang input supplies the literal
antidiagonal representative; quotient multiplication then proves the entire
GIVEN-N conjugation identity. No new radical/trace proof or rational Spin onto.
WORK source; Central2 FULL and independent source/own/native gates remain. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.OddDOriginalPinnedRegularGeneratorsR67
open CenteredJordanSumR2 OddDOriginalOrthogonalOddChainsR58
open OddDOriginalSpinRadicalThetaR58 OddDOriginalEquivariantSpinEmbeddingR59
open OddDOriginalFixedVolumeLowerR59 OddDOriginalPinnedCoordinateMapsR67
open OddDOriginalPinnedFiniteCorrectionsR67 OddDOriginalPinnedRadicalGeneratorsR67
open OddDOriginalCanonicalMatrixGeneratorsR67 MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3

local macro "cachedRegularLift" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1CaseARegularLiftR67
    `Feit.OddDOriginalY1CaseARegularLiftR67.regular_lift_of_adjoint_fixed)).raw⟩

private theorem regular_conjugation_from_spin_formula
    {H T G : Type} [Group H] [CommGroup T] [Group G]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (N : Subgroup G)
    (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
    (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
    (hj : Function.Injective j) (h : H) (a : G) (t : T)
    (hclass : (model a).val =
      QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (h,t))
    (alpha beta : MulAut N)
    (hformula : ∀ v : N,
      ((spinEquivN j FH FT FZ hFZ hjF N model hN hj).symm (alpha v)).val =
        h * ((spinEquivN j FH FT FZ hFZ hjF N model hN hj).symm (beta v)).val * h⁻¹) :
    ∀ v : N, (alpha v).val = a * (beta v).val * a⁻¹ := by
  let eN := spinEquivN j FH FT FZ hFZ hjF N model hN hj
  have hmap : ∀ u : N, (model u.val).val =
      OddDOriginalBoundaryCoordinatesR57.spin j (eN.symm u).val := by
    intro u
    have hm := spinIntoN_model j FH FT FZ hFZ hjF N model hN (eN.symm u)
    change (model (eN (eN.symm u)).val).val = _ at hm
    simpa only [eN.apply_symm_apply] using hm
  intro v
  apply model.injective
  apply Subtype.ext
  calc
    _ = OddDOriginalBoundaryCoordinatesR57.spin j (eN.symm (alpha v)).val := hmap _
    _ = OddDOriginalBoundaryCoordinatesR57.spin j
        (h * (eN.symm (beta v)).val * h⁻¹) := by rw [hformula]
    _ = (model (a * (beta v).val * a⁻¹)).val := by
      have hmodel : (model (a * (beta v).val * a⁻¹)).val =
          (model a).val * (model (beta v).val).val * (model a).val⁻¹ := by
        simp only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv]
      rw [hmodel,hclass,hmap]
      change QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j)
          (h * (eN.symm (beta v)).val * h⁻¹,1) =
        QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (h,t) *
          QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j)
            ((eN.symm (beta v)).val,1) *
          (QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (h,t))⁻¹
      rw [← map_inv,← map_mul,← map_mul]
      congr 1
      apply Prod.ext
      · rfl
      · simp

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

variable (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t)

include hAlgClosed hpPrime algebraPF algebraPK towerPFK hp hf hn ha hodd hdim
  hgamma2 hQ2 hcard hSigmaP hcomm hPhi0 hGamma0 hCover hGram hB0 hQGram hQdet
  hQPrime hBasis hPinnedF hKernel hOnto hroot htwo hX hformula hLangT in
/-- The SAME corrected actions are regular-G conjugations after the SAME pinned generators. -/
theorem original_regular_generators :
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
            ((∀ v : N, (eN.symm (AP v)).val = hP * (eN.symm (Phi v)).val * hP⁻¹) ∧
            (∀ v : N, (eN.symm (AG v)).val = hG * (eN.symm (Gamma v)).val * hG⁻¹) ∧
            (∀ u : Uin, (BP u).val = AP u.val) ∧
            (∀ u : Uin, (BG u).val = AG u.val) ∧
            (∀ u : Uin, thetaN (BP u) = thetaN u) ∧
            (∀ u : Uin, thetaN (BG u) = thetaN u)) ∧
            ∃ aP aG : G, ∃ tP tG : T,
              (model aP).val = QuotientGroup.mk'
                (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (hP,tP) ∧
              (model aG).val = QuotientGroup.mk'
                (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (hG,tG) ∧
              (∀ v : N, (AP v).val = aP * (Phi v).val * aP⁻¹) ∧
              (∀ v : N, (AG v).val = aG * (Gamma v).val * aG⁻¹) := by
  intro eN
  obtain ⟨EP,EG,Phi,Gamma,hAll,hPair⟩ := original_radical_generators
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
    (hKernel := hKernel) (hOnto := hOnto) (Pbar := Pbar) (Ubar := Ubar) (piF := piF) (r := r) (x := x) (y := y) (c := c) (hroot := hroot) (Uin := Uin) (hU := hU) (thetaN := thetaN) (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix) (hX := hX) (hformula := hformula)
  refine ⟨EP,EG,Phi,Gamma,hAll,?_⟩
  intro s0
  obtain ⟨RP,hRP,hP,hG,hhP,hhG,hPz,hGz,AP,AG,BP,BG,hAP,hAG,hBP,hBG,hBPt,hBGt⟩ :=
    hPair s0
  have hPFix : QuotientGroup.mk' (Subgroup.center H) (FH hP) =
      QuotientGroup.mk' (Subgroup.center H) hP := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using hPz
  have hGFix : QuotientGroup.mk' (Subgroup.center H) (FH hG) =
      QuotientGroup.mk' (Subgroup.center H) hG := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using hGz
  obtain ⟨aP,tP,hClassP⟩ := cachedRegularLift j FH FT FZ hFZ hjF model hLangT hP hPFix
  obtain ⟨aG,tG,hClassG⟩ := cachedRegularLift j FH FT FZ hFZ hjF model hLangT hG hGFix
  have hRegularP := regular_conjugation_from_spin_formula j FH FT FZ hFZ hjF N
    model hN hj hP aP tP hClassP AP Phi hAP
  have hRegularG := regular_conjugation_from_spin_formula j FH FT FZ hFZ hjF N
    model hN hj hG aG tG hClassG AG Gamma hAG
  exact ⟨RP,hRP,hP,hG,hhP,hhG,hPz,hGz,AP,AG,BP,BG,
    ⟨hAP,hAG,hBP,hBG,hBPt,hBGt⟩,aP,aG,tP,tG,hClassP,hClassG,hRegularP,hRegularG⟩
end Original
end Feit.OddDOriginalPinnedRegularGeneratorsR67
