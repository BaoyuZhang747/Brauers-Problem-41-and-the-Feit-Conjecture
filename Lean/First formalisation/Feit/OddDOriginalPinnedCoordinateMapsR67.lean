import Feit.OddDOriginalOrthogonalOddChainsR58
import Feit.OddDOriginalEquivariantSpinEmbeddingR59
import Feit.FiniteFieldFixedMatricesR3

/-! The first original pinned-generator attachment in the SAME odd-chain basis.
PIN-P1--P4 are the precisely allocated standard ordinary-D pinning, natural
cover and simultaneous rational-basis interpretation (MT11.12,21.3,22.5--22.9;
MT9.14--9.16/Table9.2 and GM1.3.11/1.3.20). The displayed model equations are
interpreted corollaries at the actual maps, not formulas for arbitrary covers.

The primal twist e is distinct from the dual/partition bit tau. In particular,
Case C tau=1 does NOT force e=1. This module uses e in BOTH the defining pinned
Frobenius and the actual rational basis equation. It derives the coordinate
transporters and their finite-field descent, then actual automorphisms of the
GIVEN N via the retained original regular model. No radical, theta, generator
closure, selected-pair or full actor outcome is supplied or claimed here. -/

noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalPinnedCoordinateMapsR67

open CenteredJordanSumR2 OddDOriginalOrthogonalOddChainsR58
open MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3
open OddDOriginalEquivariantSpinEmbeddingR59

section Elementary
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

private def pullGram (C : (Matrix I I K)ˣ) (B : Matrix I I K) : Matrix I I K :=
  C.val.transpose * B * C.val

private theorem pullGram_mul (C D : (Matrix I I K)ˣ) (B : Matrix I I K) :
    pullGram (C * D) B = pullGram D (pullGram C B) := by
  simp only [pullGram, Units.val_mul, Matrix.transpose_mul, mul_assoc]

private theorem pullGram_coefficients (sigma : K ≃+* K)
    (C : (Matrix I I K)ˣ) (B : Matrix I I K) :
    pullGram (coefficients sigma C) (B.map sigma) = (pullGram C B).map sigma := by
  simp only [pullGram, coefficients_val, Matrix.map_mul, Matrix.transpose_map]

/-- The actual pinned prime transporter in the chosen basis. -/
def primeTransporter (C : (Matrix I I K)ˣ) (sigma : K ≃+* K) :
    (Matrix I I K)ˣ := C⁻¹ * coefficients sigma C

/-- The actual pinned graph matrix in the SAME basis. -/
def graphTransporter (C Q : (Matrix I I K)ˣ) : (Matrix I I K)ˣ := C⁻¹ * Q * C

private theorem prime_gram (C : (Matrix I I K)ˣ) (sigma : K ≃+* K)
    (B0 B : Matrix I I K) (hB : B = pullGram C B0) (hB0 : B0.map sigma = B0) :
    (primeTransporter C sigma).val.transpose * B * (primeTransporter C sigma).val =
      B.map sigma := by
  change pullGram (primeTransporter C sigma) B = B.map sigma
  rw [hB, ← pullGram_mul]
  have hCE : C * primeTransporter C sigma = coefficients sigma C := by
    simp only [primeTransporter, mul_inv_cancel_left]
  rw [hCE]
  simpa only [hB0] using (pullGram_coefficients sigma C B0)

private theorem graph_gram (C Q : (Matrix I I K)ˣ) (B0 B : Matrix I I K)
    (hB : B = pullGram C B0) (hQ : pullGram Q B0 = B0) :
    (graphTransporter C Q).val.transpose * B * (graphTransporter C Q).val = B := by
  change pullGram (graphTransporter C Q) B = B
  rw [hB, ← pullGram_mul]
  have hCE : C * graphTransporter C Q = Q * C := by
    simp only [graphTransporter, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hCE, pullGram_mul, hQ]

private theorem graph_det (C Q : (Matrix I I K)ˣ) (hQ : Matrix.det Q.val = -1) :
    Matrix.det (graphTransporter C Q).val = -1 := by
  change Matrix.det (C⁻¹.val * Q.val * C.val) = -1
  exact (Matrix.det_units_conj' C Q.val).trans hQ

private theorem fixed_prime_power (p : ℕ) (x : K) (hx : x ^ p = x) (f : ℕ) :
    x ^ (p ^ f) = x := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, pow_mul, ih, hx]

variable {F : Type*} [Field F] [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K]

private theorem coefficients_q_commute (sigma : K ≃+* K) (C : (Matrix I I K)ˣ) :
    coefficients (qFrobeniusEquiv F K) (coefficients sigma C) =
      coefficients sigma (coefficients (qFrobeniusEquiv F K) C) := by
  apply Units.ext
  ext i j
  change qFrobeniusEquiv F K (sigma (C.val i j)) =
    sigma (qFrobeniusEquiv F K (C.val i j))
  simp only [qFrobeniusEquiv_apply, map_pow]

private theorem graph_q_fixed (p f : ℕ) (hcard : Nat.card F = p ^ f)
    (sigma : K ≃+* K) (hsigma : ∀ x, sigma x = x ^ p)
    (Q : (Matrix I I K)ˣ) (hQ : coefficients sigma Q = Q) :
    coefficients (qFrobeniusEquiv F K) Q = Q := by
  apply Units.ext
  ext i j
  have hp := congrArg (fun U : (Matrix I I K)ˣ => U.val i j) hQ
  change sigma (Q.val i j) = Q.val i j at hp
  rw [hsigma] at hp
  change qFrobeniusEquiv F K (Q.val i j) = Q.val i j
  rw [qFrobeniusEquiv_apply, hcard]
  exact fixed_prime_power p (Q.val i j) hp f

private theorem prime_transporter_fixed (C Q : (Matrix I I K)ˣ)
    (sigma : K ≃+* K) (e : Bool)
    (hC : coefficients (qFrobeniusEquiv F K) C = Q ^ e.toNat * C)
    (hQ : coefficients sigma Q = Q) :
    coefficients (qFrobeniusEquiv F K) (primeTransporter C sigma) =
      primeTransporter C sigma := by
  calc
    _ = (coefficients (qFrobeniusEquiv F K) C)⁻¹ *
        coefficients sigma (coefficients (qFrobeniusEquiv F K) C) := by
      simp only [primeTransporter, map_mul, map_inv, coefficients_q_commute]
    _ = (Q ^ e.toNat * C)⁻¹ * coefficients sigma (Q ^ e.toNat * C) := by rw [hC]
    _ = primeTransporter C sigma := by
      simp only [primeTransporter, map_mul, map_pow, hQ]
      group

private theorem graph_transporter_fixed (C Q : (Matrix I I K)ˣ) (e : Bool)
    (hC : coefficients (qFrobeniusEquiv F K) C = Q ^ e.toNat * C)
    (hQ : coefficients (qFrobeniusEquiv F K) Q = Q) :
    coefficients (qFrobeniusEquiv F K) (graphTransporter C Q) =
      graphTransporter C Q := by
  simp only [graphTransporter, map_mul, map_inv, hC, hQ]
  cases e <;> simp only [Bool.toNat_false, Bool.toNat_true, pow_zero, pow_one, one_mul]
  <;> group
end Elementary

section PointMaps
variable {H H0 : Type*} [Group H] [Group H0]

/-- Transport through the SAME actual pinning equivalence. -/
def pinnedPoint (ePin : H ≃* H0) (alpha : MulAut H0) : MulAut H :=
  (ePin.trans alpha).trans ePin.symm

private theorem pinned_commutes (ePin : H ≃* H0) (FH : H →* H)
    (standardF alpha : MulAut H0)
    (hF : ∀ h, ePin (FH h) = standardF (ePin h)) (hc : Commute alpha standardF)
    (h : H) : FH (pinnedPoint ePin alpha h) = pinnedPoint ePin alpha (FH h) := by
  apply ePin.injective
  change ePin (FH (ePin.symm (alpha (ePin h)))) =
    ePin (ePin.symm (alpha (ePin (FH h))))
  rw [ePin.apply_symm_apply, hF, ePin.apply_symm_apply, hF]
  exact (congrArg (fun a : MulAut H0 => a (ePin h)) hc).symm

/-- Restriction uses the proved commutation, including for the inverse. -/
def fixedRestriction (FH : H →* H) (alpha : MulAut H)
    (hc : ∀ h, FH (alpha h) = alpha (FH h)) :
    MulAut (FH.eqLocus (MonoidHom.id H)) where
  toFun h := ⟨alpha h.val, by
    change FH (alpha h.val) = alpha h.val
    rw [hc, show FH h.val = h.val from h.property]⟩
  invFun h := ⟨alpha.symm h.val, by
    change FH (alpha.symm h.val) = alpha.symm h.val
    apply alpha.injective
    rw [← hc, alpha.apply_symm_apply]
    exact h.property⟩
  left_inv h := Subtype.ext (alpha.symm_apply_apply h.val)
  right_inv h := Subtype.ext (alpha.apply_symm_apply h.val)
  map_mul' h k := Subtype.ext (map_mul alpha h.val k.val)

@[simp] theorem fixedRestriction_val (FH : H →* H) (alpha : MulAut H)
    (hc : ∀ h, FH (alpha h) = alpha (FH h))
    (h : FH.eqLocus (MonoidHom.id H)) :
    (fixedRestriction FH alpha hc h).val = alpha h.val := rfl

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

private theorem pinned_prime_cover (ePin : H ≃* H0)
    (pi0 : H0 →* (Matrix I I K)ˣ) (piK : H →* (Matrix I I K)ˣ)
    (phi : MulAut H0) (sigma : K ≃+* K) (C : (Matrix I I K)ˣ)
    (hcover : ∀ h, piK h = C⁻¹ * pi0 (ePin h) * C)
    (hphi : ∀ h, pi0 (phi h) = coefficients sigma (pi0 h)) (h : H) :
    piK (pinnedPoint ePin phi h) =
      primeTransporter C sigma * coefficients sigma (piK h) *
        (primeTransporter C sigma)⁻¹ := by
  simp only [hcover, pinnedPoint, MulEquiv.trans_apply, ePin.apply_symm_apply,
    hphi, primeTransporter, map_mul, map_inv]
  group

private theorem pinned_graph_cover (ePin : H ≃* H0)
    (pi0 : H0 →* (Matrix I I K)ˣ) (piK : H →* (Matrix I I K)ˣ)
    (gamma : MulAut H0) (C Q : (Matrix I I K)ˣ)
    (hcover : ∀ h, piK h = C⁻¹ * pi0 (ePin h) * C)
    (hgamma : ∀ h, pi0 (gamma h) = Q * pi0 h * Q⁻¹) (h : H) :
    piK (pinnedPoint ePin gamma h) =
      graphTransporter C Q * piK h * (graphTransporter C Q)⁻¹ := by
  simp only [hcover, pinnedPoint, MulEquiv.trans_apply, ePin.apply_symm_apply,
    hgamma, graphTransporter]
  group
end PointMaps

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
/-- SAME original chain basis, primal e, fixed Spin and GIVEN N. The finite
matrix witnesses are obtained by actual coefficient descent, not assumed. -/
theorem original_pinned_generators :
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
          (unitEmbedding (algebraMap F K) EG)⁻¹) := by
  intro eN
  have hP : ∀ h, FH (pinnedPoint ePin phi0 h) = pinnedPoint ePin phi0 (FH h) :=
    pinned_commutes ePin FH _ phi0 hPinnedF
      (((Commute.refl phi0).pow_right f).mul_right (hcomm.pow_right e.toNat))
  have hG : ∀ h, FH (pinnedPoint ePin gamma0 h) = pinnedPoint ePin gamma0 (FH h) :=
    pinned_commutes ePin FH _ gamma0 hPinnedF
      ((hcomm.symm.pow_right f).mul_right ((Commute.refl gamma0).pow_right e.toNat))
  let Phi : MulAut N := (eN.symm.trans
    (fixedRestriction FH (pinnedPoint ePin phi0) hP)).trans eN
  let Gamma : MulAut N := (eN.symm.trans
    (fixedRestriction FH (pinnedPoint ePin gamma0) hG)).trans eN
  have hPhi (x : N) : (eN.symm (Phi x)).val = pinnedPoint ePin phi0 (eN.symm x).val := by
    simp only [Phi, MulEquiv.trans_apply, eN.symm_apply_apply, fixedRestriction_val]
  have hGamma (x : N) : (eN.symm (Gamma x)).val = pinnedPoint ePin gamma0 (eN.symm x).val := by
    simp only [Gamma, MulEquiv.trans_apply, eN.symm_apply_apply, fixedRestriction_val]
  obtain ⟨EP,hEP⟩ := (fixed_iff_exists_unit (algebraMap F K) (qFrobeniusEquiv F K)
    (qFrobeniusEquiv_apply F K) (primeTransporter C sigmaP)).mp
      (prime_transporter_fixed C Q sigmaP e hBasis hQPrime)
  have hQq := graph_q_fixed p f hcard sigmaP hSigmaP Q hQPrime
  obtain ⟨EG,hEG⟩ := (fixed_iff_exists_unit (algebraMap F K) (qFrobeniusEquiv F K)
    (qFrobeniusEquiv_apply F K) (graphTransporter C Q)).mp
      (graph_transporter_fixed C Q e hBasis hQq)
  have hpCover := pinned_prime_cover ePin pi0 piK phi0 sigmaP C hCover hPhi0
  have hgCover := pinned_graph_cover ePin pi0 piK gamma0 C Q hCover hGamma0
  refine ⟨EP,EG,Phi,Gamma,hEP,hEG,
    prime_gram C sigmaP B0 _ hGram hB0,
    graph_gram C Q B0 _ hGram hQGram,graph_det C Q hQdet,
    hpCover,hgCover,hP,hG,?_,?_,?_,?_⟩
  · intro x
    rw [hPhi]
    exact ePin.apply_symm_apply _
  · intro x
    rw [hGamma]
    exact ePin.apply_symm_apply _
  · intro x
    rw [hPhi,hEP]
    exact hpCover _
  · intro x
    rw [hGamma,hEG]
    exact hgCover _
end Original
end Feit.OddDOriginalPinnedCoordinateMapsR67
