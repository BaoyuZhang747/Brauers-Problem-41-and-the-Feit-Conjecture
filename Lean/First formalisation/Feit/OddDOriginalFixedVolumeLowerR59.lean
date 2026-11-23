import Feit.OddDOriginalFixedVolumeProjectorR59
import Feit.OddDOriginalCentralizerThetaR58

/-! The SAME fixed even-volume subgroup acts on the original theta projector.
The actual P_gamma/R_u(P_gamma) and graded-centralizer membership derive its
normalizer map. The literal Clifford X-centralizer equation and prescribed
psi trace formula then derive theta invariance and the originalLower map.
No E-action, theta-invariance, lower-map or lower-map-square outcome is supplied.
Case C uses the equivariant central quotient throughout, with no fixed omega.

The radical normality and EH<=Pbar clauses refer only to the designated original
P_gamma, its unipotent radical, and EH<=C_H(X,gamma)<=C_H(gamma)<=P_gamma.
They are not inferred merely from OriginalRootInput or X-centralization.
The same negative charge, packet/Taylor incidence and all original geometric
interpretations remain separate; source151 is not widened by this module. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalFixedVolumeLowerR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalFixedVolumeCentreR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeProjectorR59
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

variable {H T G : Type} [Group H] [CommGroup T] [Group G]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
  (N : Subgroup G)
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
  (U : Subgroup N) (Ubar : Subgroup H)
  (hU : U = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))

/-- The literal original radical image, without an independently supplied equivalence. -/
def baseRadicalMap : originalU FH Ubar →* U where
  toFun u := ⟨spinIntoN j FH FT FZ hFZ hjF N model hN u.val, by
    rw [hU]
    exact ⟨u.val,u.property,rfl⟩⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ _ _

private theorem base_surjective : Function.Surjective
    (baseRadicalMap j FH FT FZ hFZ hjF N model hN U Ubar hU) := by
  intro u
  have hu : u.val ∈ (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN) :=
    (congrArg (fun V : Subgroup N => u.val ∈ V) hU).mp u.property
  obtain ⟨v,hv,he⟩ := hu
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

/-- Radical normality and the actual graded-centralizer membership produce
the normalizer map, before any assertion about theta. -/
def normalizerMap (Pbar EH : Subgroup H) (hUP : Ubar ≤ Pbar) (hEP : EH ≤ Pbar)
    [(Ubar.subgroupOf Pbar).Normal] : originalFixed EH FH →* Subgroup.normalizer (U : Set N) :=
  ((spinIntoN j FH FT FZ hFZ hjF N model hN).comp (originalFixed EH FH).subtype).codRestrict _ (by
    intro b
    have hP : Pbar ≤ Subgroup.normalizer (Ubar : Set H) :=
      Subgroup.le_normalizer_of_normal_subgroupOf hUP
    have hb : b.val ∈ (Subgroup.normalizer (Ubar : Set H)).comap (fixedSpin FH).subtype :=
      hP (hEP b.property)
    have hb' := Ubar.le_normalizer_comap (fixedSpin FH).subtype hb
    have hn := (originalU FH Ubar).le_normalizer_map
      (spinIntoN j FH FT FZ hFZ hjF N model hN) ⟨b.val,hb',rfl⟩
    exact (congrArg (fun V : Subgroup N =>
      spinIntoN j FH FT FZ hFZ hjF N model hN b.val ∈ Subgroup.normalizer (V : Set N)) hU).mpr hn)

variable (Pbar EH : Subgroup H) (hEP : EH ≤ Pbar)
  [hRadicalNormal : (Ubar.subgroupOf Pbar).Normal]
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ s, coeff s ≠ 0) (hodd : ∀ s, Odd (lengths s))
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (r : ℕ) (x : Fin r → K → H)
  (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ) (scale : Fin r → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF r x y scale)

include hroot in
private theorem original_nilpotent (u : originalU FH Ubar) :
    IsNilpotent ((piF u.val).val - 1) := by
  have hu := (radicalMap lengths coeff hcoeff hodd FH Pbar Ubar
    piK piF r x y scale hroot u).property.2
  exact WeightedMatrixFiltrationR2.isNilpotent_of_positive_filtration
    (weights lengths) 1 (by decide) _ hu

variable (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (theta : Irr U) (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : ∀ b ∈ EH,
    (piK b).val * Xmatrix.map (algebraMap Fq K) * ((piK b)⁻¹).val =
      Xmatrix.map (algebraMap Fq K))
  (hformula : ∀ u : originalU FH Ubar,
    theta (baseRadicalMap j FH FT FZ hFZ hjF N model hN U Ubar hU u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))

include hj htwo hcentral hformula in
/-- The actual finite normalizer action fixes the SAME prescribed theta. -/
theorem theta_invariant (b : originalFixed EH FH) (u : U) :
    theta (U.normalizerMonoidHom
      (normalizerMap j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH
        hroot.radical_in_parabolic hEP b) u) = theta u := by
  have hsum : (2 : Fq)⁻¹ + (2 : Fq)⁻¹ = 1 := by
    calc
      (2 : Fq)⁻¹ + (2 : Fq)⁻¹ = 2 * (2 : Fq)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ htwo
  have hsurj := base_surjective j FH FT FZ hFZ hjF N model hN U Ubar hU
  obtain ⟨u0,rfl⟩ := hsurj u
  obtain ⟨v,hv⟩ := hsurj (U.normalizerMonoidHom
    (normalizerMap j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH
      hroot.radical_in_parabolic hEP b)
    (baseRadicalMap j FH FT FZ hFZ hjF N model hN U Ubar hU u0))
  have he : b.val.val * u0.val.val * b.val.val⁻¹ = v.val.val := by
    have heN := congrArg (fun w : U => (w : N)) hv
    change spinIntoN j FH FT FZ hFZ hjF N model hN v.val =
      spinIntoN j FH FT FZ hFZ hjF N model hN b.val *
        spinIntoN j FH FT FZ hFZ hjF N model hN u0.val *
          (spinIntoN j FH FT FZ hFZ hjF N model hN b.val)⁻¹ at heN
    let u1 : FH.eqLocus (MonoidHom.id H) := ⟨u0.val.val, u0.val.property⟩
    have heS : b.val * u1 * b.val⁻¹ =
        (⟨v.val.val, v.val.property⟩ : FH.eqLocus (MonoidHom.id H)) := by
      apply (spinIntoN_bijective j FH FT FZ hFZ hjF N model hN hj).1
      have hu1 : u1 = u0.val := by
        apply Subtype.ext
        rfl
      have hv1 : (⟨v.val.val, v.val.property⟩ : FH.eqLocus (MonoidHom.id H)) = v.val := by
        apply Subtype.ext
        rfl
      rw [map_mul, map_mul, map_inv, hu1, hv1]
      exact heN.symm
    exact congrArg Subtype.val heS
  have hsq (w : originalU FH Ubar) :
      (piF w.val).val.map (algebraMap Fq K) = (piK w.val.val).val := by
    simpa only [unitEmbedding_val] using congrArg Units.val (hroot.rational_square w.val)
  have hm : (piF v.val).val.map (algebraMap Fq K) =
      (piK b.val.val).val * (piF u0.val).val.map (algebraMap Fq K) * ((piK b.val.val)⁻¹).val := by
    rw [hsq v,hsq u0,← he,map_mul,map_mul,map_inv]
    rfl
  have htrace := scalar_trace_conjugate (2 : Fq)⁻¹ (2 : Fq)⁻¹ hsum
    Xmatrix (piF u0.val).val (piF v.val).val
    (original_nilpotent FH Ubar Pbar lengths coeff hcoeff hodd piK piF r x y scale hroot u0)
    (original_nilpotent FH Ubar Pbar lengths coeff hcoeff hodd piK piF r x y scale hroot v)
    (piK b.val.val) (hcentral b.val.val b.property) hm
  rw [← hv,hformula,hformula,htrace]

/-- Construct the literal original lower-stabilizer inclusion, removing i and hi. -/
def lowerInclusion : originalFixed EH FH →* SelectorStabilizerGeometryR2.originalLower U theta where
  toFun b := ⟨spinIntoN j FH FT FZ hFZ hjF N model hN b.val, by
    refine ⟨⟨normalizerMap j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH
      hroot.radical_in_parabolic hEP b, ?_⟩,rfl⟩
    apply (Irr.automorphism_eq_self_iff _ theta).mpr
    intro u
    exact theta_invariant j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF r x y scale hroot hj p psi htwo theta Xmatrix hcentral hformula b u⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ _ _

/-- The resulting map is the actual Spin image, not a replacement subgroup. -/
theorem lowerInclusion_apply (b : originalFixed EH FH) :
    (lowerInclusion j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF r x y scale hroot hj p psi htwo theta Xmatrix hcentral hformula b : N) =
      spinIntoN j FH FT FZ hFZ hjF N model hN b.val := rfl

variable {A : Type} [Group A] {s : ℕ}
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (hVolume : OddDOriginalVolumeRelationsR59.OriginalVolumeInput
    zH minusOne volumeH cliff generator FH FA delta)
  (hSigned : OriginalSignedInput zH EH volumeH)
  [Finite G] (rho : Irr G) (chi : Irr N) (hAbove : Irr.LiesAbove N.subtype chi rho)
  (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
  (hnegative : (scalarCharacter zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model rho
    (scalarGenerator zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned) : ℂ) = -1)
  (hpos : 0 < Module.finrank ℂ (IsotypicStabilizerTraceR2.space chi.realization.representation U theta))

include hRadicalNormal hEP hroot hj htwo hcentral hformula hVolume hSigned hAbove hzH hz hnegative hpos in
/-- Case A on the SAME projector, with its lower map and square now constructed. -/
theorem case_A_projector_dimension (hs : 0 < s) (a : ZMod 2) (hd : delta = fun _ => a) :
    2^(s-1) ≤ Module.finrank ℂ (IsotypicStabilizerTraceR2.space chi.realization.representation U theta) := by
  exact OddDOriginalFixedVolumeProjectorR59.case_A_projector_dimension
    zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model N hN rho chi hAbove U theta
    (lowerInclusion j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF r x y scale hroot hj p psi htwo theta Xmatrix hcentral hformula)
    (lowerInclusion_apply j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF r x y scale hroot hj p psi htwo theta Xmatrix hcentral hformula)
    hzH hz hnegative hpos hs a hd

include hRadicalNormal hEP hroot hj htwo hcentral hformula hVolume hSigned hAbove hzH hz hnegative hpos in
/-- Case C on the SAME projector, without a supplied lower action or fixed omega. -/
theorem case_C_projector_dimension (hs : 0 < s) (hd : (∑ k, delta k) = 1) :
    2^(s-1) ≤ Module.finrank ℂ (IsotypicStabilizerTraceR2.space chi.realization.representation U theta) := by
  exact OddDOriginalFixedVolumeProjectorR59.case_C_projector_dimension
    zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model N hN rho chi hAbove U theta
    (lowerInclusion j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF r x y scale hroot hj p psi htwo theta Xmatrix hcentral hformula)
    (lowerInclusion_apply j FH FT FZ hFZ hjF N model hN U Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF r x y scale hroot hj p psi htwo theta Xmatrix hcentral hformula)
    hzH hz hnegative hpos hs hd

end Feit.OddDOriginalFixedVolumeLowerR59
