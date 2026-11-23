import Feit.OddDOriginalSpinFamilyR58
import Feit.CayleyConjugationR2
import Feit.TraceAdditiveCharacterTransportR2

/-! The defining original centralizer fixes the SAME prescribed theta.

The sole new primitive identifies the designated C = C(X,gamma) action on X
through the actual regular quotient and Clifford projection. This is the
manuscript's defining-object interpretation, not a new published theorem or an
inhabitant for arbitrary models. Algebraic quotient representatives suffice:
neither the Spin representative nor its SO matrix is assumed rational.

The regular embedding constructs the same base radical map. Its surjectivity,
the faithful Spin inclusion, the actual rational coefficient square and Cayley
conjugation derive the scalar trace equality. Only then is the SAME arbitrary
prescribed additive character applied. No theta invariance or value-field
outcome is an input. Other original Case-B dictionaries remain separate. -/

noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalCentralizerThetaR58
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinFamilyR58
open CenteredJordanSumR2 OddDOriginalOrthogonalOddChainsR58
open AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3

private theorem scalar_trace_conjugate
    {Fq K I : Type*} [Field Fq] [Field K] [Algebra Fq K]
    [Fintype I] [DecidableEq I]
    (delta epsilon : Fq) (hsum : delta + epsilon = 1)
    (X M M' : Matrix I I Fq)
    (hM : IsNilpotent (M - 1)) (hM' : IsNilpotent (M' - 1))
    (g : (Matrix I I K)ˣ)
    (hX : g.val * X.map (algebraMap Fq K) * (g⁻¹).val = X.map (algebraMap Fq K))
    (hconj : M'.map (algebraMap Fq K) =
      g.val * M.map (algebraMap Fq K) * (g⁻¹).val) :
    Matrix.trace (X * cayley delta epsilon M') =
      Matrix.trace (X * cayley delta epsilon M) := by
  let f : Matrix I I Fq →ₐ[Fq] Matrix I I K := (Algebra.ofId Fq K).mapMatrix
  have hmap (A : Matrix I I Fq) (hA : IsNilpotent (A - 1)) :
      (cayley delta epsilon A).map (algebraMap Fq K) =
        cayley delta epsilon (A.map (algebraMap Fq K)) :=
    map_cayley f delta epsilon hsum A hA
  have hMK : IsNilpotent (M.map (algebraMap Fq K) - 1) := by
    obtain ⟨n, hn⟩ := hM
    refine ⟨n, ?_⟩
    change (f M - 1) ^ n = 0
    calc
      (f M - 1) ^ n = f ((M - 1) ^ n) := by rw [map_pow, map_sub, map_one]
      _ = 0 := by rw [hn, map_zero]
  apply (algebraMap Fq K).injective
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace,
    Matrix.map_mul, Matrix.map_mul, hmap M' hM', hmap M hM,
    hconj, cayley_conjugate g delta epsilon hsum _ hMK]
  simpa only [TraceAdditiveCharacterTransportR2.matrixPairing, hX] using
    TraceAdditiveCharacterTransportR2.matrixPairing_conjugate K g
      (X.map (algebraMap Fq K))
      (cayley delta epsilon (M.map (algebraMap Fq K)))

variable {H T G C Pair : Type} [Group H] [CommGroup T] [Group G] [Group C]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel j, (FH.prodMap FT) z = z)
  (N : Subgroup G)
  (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
  (hN : N = (spinImage j FH FT hf).comap model.toMonoidHom)
  (U : Pair → Subgroup N) (p0 : Pair) (Ubar : Subgroup H)
  (hUbase : U p0 = (originalU FH Ubar).map (spinIntoN j FH FT hf N model hN))

private theorem base_surjective :
    Function.Surjective (baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase) := by
  intro u
  have hu : u.val ∈ (originalU FH Ubar).map (spinIntoN j FH FT hf N model hN) :=
    (congrArg (fun V : Subgroup N => u.val ∈ V) hUbase).mp u.property
  obtain ⟨v, hv, he⟩ := hu
  exact ⟨⟨v, hv⟩, Subtype.ext he⟩

private theorem base_model (u : originalU FH Ubar) :
    (model (((baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase u : U p0) : N) : G)).val =
      OddDOriginalBoundaryCoordinatesR57.spin j u.val.val := by
  change (model (model.symm (rationalSpin j FH FT hf u.val))).val = _
  rw [model.apply_symm_apply]
  rfl

private theorem spin_conjugate (h u : H) (t : T) :
    OddDOriginalBoundaryCoordinatesR57.spin j (h * u * h⁻¹) =
      QuotientGroup.mk' (diagonalKernel j) (h, t) *
        OddDOriginalBoundaryCoordinatesR57.spin j u *
          (QuotientGroup.mk' (diagonalKernel j) (h, t))⁻¹ := by
  have he : (h, t) * (u, (1 : T)) * (h, t)⁻¹ = (h * u * h⁻¹, 1) := by
    apply Prod.ext
    · rfl
    · change t * 1 * t⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
  have hq := congrArg (QuotientGroup.mk' (diagonalKernel j)) he
  change QuotientGroup.mk' (diagonalKernel j) (h * u * h⁻¹, 1) =
    QuotientGroup.mk' (diagonalKernel j) (h, t) *
      QuotientGroup.mk' (diagonalKernel j) (u, 1) *
        (QuotientGroup.mk' (diagonalKernel j) (h, t))⁻¹
  simpa only [map_mul, map_inv] using hq.symm

variable (FC : C →* C)
  (phi : FC.eqLocus (MonoidHom.id C) →* G)
  (action : FC.eqLocus (MonoidHom.id C) →* MulAut (U p0))
  (hconj : ∀ c (u : U p0),
    phi c * ((u : N) : G) * (phi c)⁻¹ = (((action c u : U p0) : N) : G))
  (iC : C →* (H × T) ⧸ diagonalKernel j)
  (hmodelC : ∀ c : FC.eqLocus (MonoidHom.id C), (model (phi c)).val = iC c)

include hconj hmodelC in
private theorem actual_conjugate (hj : Function.Injective j)
    (c : FC.eqLocus (MonoidHom.id C)) (h : H) (t : T)
    (hrep : QuotientGroup.mk' (diagonalKernel j) (h, t) = iC c)
    (u v : originalU FH Ubar)
    (hv : baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase v =
      action c (baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase u)) :
    h * u.val.val * h⁻¹ = v.val.val := by
  have he := hconj c (baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase u)
  rw [← hv] at he
  have hq := congrArg (fun g : G => (model g).val) he
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at hq
  rw [hmodelC, base_model, base_model] at hq
  apply OddDOriginalBoundaryCoordinatesR57.spin_injective j hj
  rw [spin_conjugate, hrep]
  exact hq

variable {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ s, coeff s ≠ 0) (hodd : ∀ s, Odd (lengths s))
  (Pbar : Subgroup H)
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (r : ℕ) (x : Fin r → K → H)
  (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ) (scale : Fin r → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF r x y scale)

/-- The defining X-centralizer dictionary at the SAME designated regular
quotient and Clifford matrix model. It is not inhabited for arbitrary records.
The representative is algebraic; the external central torus acts trivially. -/
def OriginalCentralizerMatrixInput
    (Xmatrix : ChainMatrix (F := Fq) lengths) : Prop :=
  ∀ (c : C) (h : H) (t : T),
    QuotientGroup.mk' (diagonalKernel j) (h, t) = iC c →
      (piK h).val * Xmatrix.map (algebraMap Fq K) * ((piK h)⁻¹).val =
        Xmatrix.map (algebraMap Fq K)

include hroot in
private theorem original_nilpotent (u : originalU FH Ubar) :
    IsNilpotent ((piF u.val).val - 1) := by
  have hu := (radicalMap lengths coeff hcoeff hodd FH Pbar Ubar
    piK piF r x y scale hroot u).property.2
  exact WeightedMatrixFiltrationR2.isNilpotent_of_positive_filtration
    (weights lengths) 1 (by decide) _ hu

include hconj hmodelC hroot in
/-- Derive exactly the original hlabel equation from the actual quotient action,
the same X-centralizer dictionary and the literal prescribed-psi trace formula. -/
theorem original_theta_invariant (hj : Function.Injective j)
    (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
    (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
    (theta : Irr (U p0)) (Xmatrix : ChainMatrix (F := Fq) lengths)
    (hcentral : OriginalCentralizerMatrixInput
      (j := j) (iC := iC) (lengths := lengths) (piK := piK) Xmatrix)
    (hformula : ∀ u : originalU FH Ubar,
      theta (baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase u) =
        psi (Algebra.trace (ZMod p) Fq (Matrix.trace
          (Xmatrix * cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val)))) :
    ∀ c u, theta (action c u) = theta u := by
  have hsum : (2 : Fq)⁻¹ + (2 : Fq)⁻¹ = 1 := by
    calc
      (2 : Fq)⁻¹ + (2 : Fq)⁻¹ = 2 * (2 : Fq)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ htwo
  have hsurj := base_surjective j FH FT hf N model hN U p0 Ubar hUbase
  intro c u
  obtain ⟨u0, rfl⟩ := hsurj u
  obtain ⟨v, hv⟩ := hsurj
    (action c (baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase u0))
  obtain ⟨⟨h, t⟩, hrep⟩ := QuotientGroup.mk'_surjective (diagonalKernel j) (iC c)
  have he := actual_conjugate (j := j) (FH := FH) (FT := FT) (hf := hf)
    (N := N) (model := model) (hN := hN) (U := U) (p0 := p0) (Ubar := Ubar)
    (hUbase := hUbase) (FC := FC) (phi := phi) (action := action)
    (hconj := hconj) (iC := iC) (hmodelC := hmodelC) hj c h t hrep u0 v hv
  have hsq (w : originalU FH Ubar) :
      (piF w.val).val.map (algebraMap Fq K) = (piK w.val.val).val := by
    simpa only [unitEmbedding_val] using congrArg Units.val (hroot.rational_square w.val)
  have hm : (piF v.val).val.map (algebraMap Fq K) =
      (piK h).val * (piF u0.val).val.map (algebraMap Fq K) * ((piK h)⁻¹).val := by
    rw [hsq v, hsq u0, ← he, map_mul, map_mul, map_inv]
    rfl
  have htrace := scalar_trace_conjugate (2 : Fq)⁻¹ (2 : Fq)⁻¹ hsum
    Xmatrix (piF u0.val).val (piF v.val).val
    (original_nilpotent (FH := FH) (Ubar := Ubar) (lengths := lengths)
      (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd) (Pbar := Pbar)
      (piK := piK) (piF := piF) (r := r) (x := x) (y := y) (scale := scale) (hroot := hroot) u0)
    (original_nilpotent (FH := FH) (Ubar := Ubar) (lengths := lengths)
      (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd) (Pbar := Pbar)
      (piK := piK) (piF := piF) (r := r) (x := x) (y := y) (scale := scale) (hroot := hroot) v)
    (piK h) (hcentral c h t hrep) hm
  rw [← hv, hformula, hformula, htrace]

end Feit.OddDOriginalCentralizerThetaR58
