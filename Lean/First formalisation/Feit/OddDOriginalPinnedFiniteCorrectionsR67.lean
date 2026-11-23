import Feit.OddDOriginalPinnedCoordinateMapsR67
import Feit.OddDOriginalCanonicalMatrixGeneratorsR67

/-! Finite Gram corrections at the SAME original pinned witnesses.
The original pinned context and all thirteen parent conclusions are retained.
D is a Gram transporter, not an isometry; the actual finite ratios D*EP^-1
and J*EG^-1 are shown to preserve the original form. A negative determinant
is corrected by J on the LEFT. No Spin lift, radical/theta covariance or full
actor conclusion is supplied or claimed. Original pinned-model applicability
and rank restrictions are inherited unchanged. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.OddDOriginalPinnedFiniteCorrectionsR67
open CenteredJordanSumR2 OddDOriginalOrthogonalOddChainsR58
open MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3
open OddDOriginalEquivariantSpinEmbeddingR59
open OddDOriginalPinnedCoordinateMapsR67 OddDOriginalCanonicalMatrixGeneratorsR67

section MatrixProofs
variable {I F K : Type*} [Fintype I] [DecidableEq I] [Field F] [Field K]

private theorem reflect_matrix (e : F →+* K) (A B : Matrix I I F)
    (h : A.map e = B.map e) : A = B := by
  ext i j
  exact e.injective (congrArg (fun M : Matrix I I K => M i j) h)

private theorem finite_gram (e : F →+* K) (B A : Matrix I I F)
    (u : (Matrix I I F)ˣ)
    (h : (unitEmbedding e u).val.transpose * B.map e * (unitEmbedding e u).val =
      A.map e) : u.val.transpose * B * u.val = A := by
  apply reflect_matrix e
  simpa only [Matrix.map_mul, unitEmbedding_val, Matrix.transpose_map] using h

private theorem finite_graph_det (e : F →+* K) (u : (Matrix I I F)ˣ)
    (h : Matrix.det (unitEmbedding e u).val = -1) : Matrix.det u.val = -1 := by
  apply e.injective
  rw [map_neg, map_one, e.map_det]
  exact h

private theorem ratio_gram (B : Matrix I I F) (u v : (Matrix I I F)ˣ)
    (h : u.val.transpose * B * u.val = v.val.transpose * B * v.val) :
    (u * v⁻¹).val.transpose * B * (u * v⁻¹).val = B := by
  have hv : (v⁻¹).val.transpose * v.val.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose v.mul_inv
  change (u.val * (v⁻¹).val).transpose * B * (u.val * (v⁻¹).val) = B
  rw [Matrix.transpose_mul]
  calc
    _ = (v⁻¹).val.transpose * (u.val.transpose * B * u.val) * (v⁻¹).val := by
      noncomm_ring
    _ = (v⁻¹).val.transpose * (v.val.transpose * B * v.val) * (v⁻¹).val := by rw [h]
    _ = ((v⁻¹).val.transpose * v.val.transpose) * B * (v.val * (v⁻¹).val) := by
      noncomm_ring
    _ = B := by rw [hv, v.mul_inv, one_mul, mul_one]

private theorem product_gram (B : Matrix I I F) (u v : (Matrix I I F)ˣ)
    (hu : u.val.transpose * B * u.val = B)
    (hv : v.val.transpose * B * v.val = B) :
    (u * v).val.transpose * B * (u * v).val = B := by
  change (u.val * v.val).transpose * B * (u.val * v.val) = B
  rw [Matrix.transpose_mul]
  calc
    _ = v.val.transpose * (u.val.transpose * B * u.val) * v.val := by noncomm_ring
    _ = B := by rw [hu, hv]

private theorem isometry_det_square (B : Matrix I I F) (hB : IsUnit B)
    (u : (Matrix I I F)ˣ) (hu : u.val.transpose * B * u.val = B) :
    Matrix.det u.val ^ 2 = 1 := by
  have hdetB : Matrix.det B ≠ 0 := (hB.map Matrix.detMonoidHom).ne_zero
  have h := congrArg Matrix.det hu
  simp only [Matrix.det_mul, Matrix.det_transpose] at h
  apply mul_right_cancel₀ hdetB
  calc
    Matrix.det u.val ^ 2 * Matrix.det B =
        Matrix.det u.val * Matrix.det B * Matrix.det u.val := by ring
    _ = Matrix.det B := h
    _ = 1 * Matrix.det B := (one_mul _).symm

private theorem negative_ratio_det (u v : (Matrix I I F)ˣ)
    (hu : Matrix.det u.val = -1) (hv : Matrix.det v.val = -1) :
    Matrix.det (u * v⁻¹).val = 1 := by
  have hvi : Matrix.det (v⁻¹).val = -1 := by
    have h := congrArg Matrix.det v.mul_inv
    simpa only [Matrix.det_mul, Matrix.det_one, hv, neg_one_mul, neg_neg] using
      congrArg (fun x : F => -x) h
  change Matrix.det (u.val * (v⁻¹).val) = 1
  rw [Matrix.det_mul, hu, hvi, neg_mul_neg, one_mul]
end MatrixProofs

section Original
variable {S F K H H0 T G : Type*} [Fintype S] [DecidableEq S]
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

include hAlgClosed hpPrime algebraPF algebraPK towerPFK hp hf hn ha hodd hdim
  hgamma2 hQ2 hcard hSigmaP hcomm hPhi0 hGamma0 hCover hGram hB0 hQGram hQdet
  hQPrime hBasis hPinnedF in
/-- Actual finite corrections at the SAME original pinned witnesses. -/
theorem original_finite_corrections :
    let eN := spinEquivN j FH FT FZ hFZ hjF N model hN hj
    ∃ EP EG : (ChainMatrix (F := F) lengths)ˣ, ∃ Phi Gamma : MulAut N,
      unitEmbedding (algebraMap F K) EP = primeTransporter C sigmaP ∧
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
          Matrix.det ((graphCorrection (F := F) lengths s0) * (primeCorrection lengths p a ha * EP⁻¹)).val = 1)) := by
  intro eN
  obtain ⟨EP, EG, Phi, Gamma, hEP, hEG, hPG, hGG, hGD, hPC, hGC,
    hPF, hGF, hPN, hGN, hPNC, hGNC⟩ := original_pinned_generators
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
  have hcoeff : ((gram lengths a).map (primeCoefficient (F := F) p)).map (algebraMap F K) =
      ((gram lengths a).map (algebraMap F K)).map sigmaP := by
    ext i j
    change algebraMap F K (primeCoefficient (F := F) p (gram lengths a i j)) =
      sigmaP (algebraMap F K (gram lengths a i j))
    rw [primeCoefficient_apply, hSigmaP, map_pow]
  have hEPGram : EP.val.transpose * gram lengths a * EP.val =
      (gram lengths a).map (primeCoefficient (F := F) p) := by
    apply finite_gram (algebraMap F K)
    rw [hEP, hcoeff]
    exact hPG
  have hEGGram : EG.val.transpose * gram lengths a * EG.val = gram lengths a := by
    apply finite_gram (algebraMap F K)
    rw [hEG]
    exact hGG
  have hEGDet : Matrix.det EG.val = -1 := by
    apply finite_graph_det (algebraMap F K)
    rw [hEG]
    exact hGD
  let KP := primeCorrection lengths p a ha * EP⁻¹
  have hKPGram : KP.val.transpose * gram lengths a * KP.val = gram lengths a :=
    ratio_gram _ _ _ ((primeCorrection_gram lengths p hp a ha).trans hEPGram.symm)
  have hKPMem : KP ∈ orthogonal lengths a ha hodd :=
    (orthogonal_iff_gram lengths a ha hodd KP).mpr hKPGram
  have hKPSquare : Matrix.det KP.val ^ 2 = 1 :=
    isometry_det_square _ (gram_invertible lengths a ha) KP hKPGram
  have hKPAlternatives : Matrix.det KP.val = 1 ∨ Matrix.det KP.val = -1 :=
    sq_eq_one_iff.mp hKPSquare
  refine ⟨EP, EG, Phi, Gamma, hEP, hEG, hPG, hGG, hGD, hPC, hGC,
    hPF, hGF, hPN, hGN, hPNC, hGNC, hEPGram, hEGGram, hEGDet,
    hKPGram, hKPMem, hKPSquare, hKPAlternatives, ?_⟩
  intro s0
  let JG := graphCorrection (F := F) lengths s0
  have hJGGram : JG.val.transpose * gram lengths a * JG.val = gram lengths a :=
    graphCorrection_gram lengths a s0
  have hJGDet : Matrix.det JG.val = -1 := graphCorrection_det lengths hodd s0
  have hKGGram : (JG * EG⁻¹).val.transpose * gram lengths a * (JG * EG⁻¹).val =
      gram lengths a := ratio_gram _ _ _ (hJGGram.trans hEGGram.symm)
  have hKGMem : JG * EG⁻¹ ∈ orthogonal lengths a ha hodd :=
    (orthogonal_iff_gram lengths a ha hodd _).mpr hKGGram
  have hKGDet : Matrix.det (JG * EG⁻¹).val = 1 := negative_ratio_det JG EG hJGDet hEGDet
  refine ⟨hKGGram, hKGMem, hKGDet, ?_⟩
  intro hneg
  have hJKGram : (JG * KP).val.transpose * gram lengths a * (JG * KP).val =
      gram lengths a := product_gram _ JG KP hJGGram hKPGram
  refine ⟨hJKGram, (orthogonal_iff_gram lengths a ha hodd _).mpr hJKGram, ?_⟩
  change Matrix.det (JG.val * KP.val) = 1
  rw [Matrix.det_mul, hJGDet, hneg, neg_mul_neg, one_mul]
end Original
end Feit.OddDOriginalPinnedFiniteCorrectionsR67
