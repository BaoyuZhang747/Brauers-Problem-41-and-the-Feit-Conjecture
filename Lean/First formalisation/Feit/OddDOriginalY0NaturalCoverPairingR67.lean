import Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The original y0 natural-cover pairing calculation. The actual quadratic
modules, vector actions, positive Frobenius and finite charge descent are
explicit inputs. The selected scalar/volume coordinate and pairing values
are derived locally, followed by one call to the passed SAME-character field
engine. No selected lift, character or volume representative is replaced. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators Matrix
open Polynomial Module
namespace Feit.OddDOriginalY0NaturalCoverPairingR67

/-- Integer coordinates in the fixed natural type-D root datum. -/
def coordinateVector {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1

/-- The span of the actual roots, before its parity description is proved. -/
def rootLattice (n : ℕ) : AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.closure {u | ∃ i j : Fin n, i ≠ j ∧
    (u = coordinateVector i - coordinateVector j ∨
      u = coordinateVector i + coordinateVector j)}

/-- Twice the coweights, in the SAME natural-coordinate convention. -/
def doubledWeights (n : ℕ) : AddSubgroup (Fin n → ℤ) where
  carrier := {a | ∀ i j, Even (a i - a j)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i j
    have h := (ha i j).add (hb i j)
    change Even ((a i + b i) - (a j + b j))
    have heq : (a i + b i) - (a j + b j) = (a i - a j) + (b i - b j) := by ring
    rw [heq]
    exact h
  neg_mem' := by
    intro a ha i j
    have h := (ha i j).neg
    change Even (-a i - -a j)
    have heq : -a i - -a j = -(a i - a j) := by ring
    rw [heq]
    exact h

/-- The uniform natural-cover diagram on an actual quadratic module.  The
special orthogonal carrier is fixed by its exact preservation/determinant
condition.  The torus is fixed by its action on an actual hyperbolic basis.
The final field is Grove's uniform full-frame reflection rule, not the image
of the selected volume element. -/
structure NaturalCoverInput
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Ring C] [Algebra K C] [Group H]
    (n : ℕ) (Q : QuadraticForm K V)
    (B : Basis (Fin n ⊕ Fin n) K V)
    (SO : Subgroup (V ≃ₗ[K] V)) (cliff : H →* C) where
  hyperbolic : ∀ v : V, Q v = ∑ i, (B.repr v) (Sum.inl i) * (B.repr v) (Sum.inr i)
  orthogonal_carrier : ∀ e : V ≃ₗ[K] V,
    e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1
  iota : V →ₗ[K] C
  iota_injective : Function.Injective iota
  vector_square : ∀ v, iota v * iota v = algebraMap K C (Q v)
  natural : H →* SO
  vector_action : ∀ h v,
    iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹
  torus : (Fin n → Kˣ) →* SO
  torus_left : ∀ t i, (torus t).val (B (Sum.inl i)) = (t i : K) • B (Sum.inl i)
  torus_right : ∀ t i,
    (torus t).val (B (Sum.inr i)) = (((t i)⁻¹ : Kˣ) : K) • B (Sum.inr i)
  centreEval : Multiplicative (doubledWeights n) →* Subgroup.center H
  centre_surjective : ∀ z : Subgroup.center H,
    ∃ a : doubledWeights n, centreEval (Multiplicative.ofAdd a) = z
  centre_kernel : ∀ a : doubledWeights n,
    centreEval (Multiplicative.ofAdd a) = 1 ↔
      ∃ u : Fin n → ℤ, u ∈ rootLattice n ∧ ∀ i, a.val i = 2 * u i
  cover_square : ∀ a : doubledWeights n,
    natural (centreEval (Multiplicative.ofAdd a) : H) =
      torus (fun i => (-1 : Kˣ) ^ a.val i)
  full_frame_rule : ∀ (E : Basis (Fin (2 * n)) K V),
    (∀ i, Q (E i) = 1) →
    (∀ i j, i ≠ j → Q (E i + E j) = 2) →
    ∀ (h : H) (c : Kˣ),
      cliff h = algebraMap K C (c : K) * (List.ofFn (fun i => iota (E i))).prod →
      ∀ v : V, (natural h).val v = -v

/-- The actual central Frobenius coboundary; its range defines the charge
quotient rather than leaving a freely chosen quotient carrier. -/
def centralCoboundary {H : Type*} [Group H]
    (FZ : Subgroup.center H →* Subgroup.center H) :
    Subgroup.center H →* Subgroup.center H where
  toFun z := FZ z * z⁻¹
  map_one' := by simp
  map_mul' := by
    intro a b
    simp only [map_mul, mul_inv_rev]
    ac_rfl

abbrev chargeQuotient {H : Type*} [Group H]
    (FZ : Subgroup.center H →* Subgroup.center H) :=
  Subgroup.center H ⧸ (centralCoboundary FZ).range

def chargeMap {H : Type*} [Group H]
    (FZ : Subgroup.center H →* Subgroup.center H) :
    Subgroup.center H →* chargeQuotient FZ :=
  QuotientGroup.mk' (centralCoboundary FZ).range

private theorem cover_algebra_nontrivial
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Ring C] [Algebra K C] [Group H]
    {n : ℕ} {Q : QuadraticForm K V} {B : Basis (Fin n ⊕ Fin n) K V}
    {SO : Subgroup (V ≃ₗ[K] V)} {cliff : H →* C}
    (I : NaturalCoverInput n Q B SO cliff) (hn : 0 < n) : Nontrivial C := by
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨⟨I.iota (B (Sum.inl i0)), 0, ?_⟩⟩
  intro h
  apply B.ne_zero (Sum.inl i0)
  apply I.iota_injective
  simpa only [map_zero] using h

private theorem primitive_eight_neg_one_ne_one {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 8) : (-1 : K) ≠ 1 := by
  have h4 : ζ ^ 4 = -1 :=
    (hζ.pow (by norm_num) (by norm_num : 8 = 4 * 2)).eq_neg_one_of_two_right
  intro h
  exact hζ.pow_ne_one_of_pos_of_lt (by norm_num : (4 : ℕ) ≠ 0)
    (by norm_num : (4 : ℕ) < 8) (h4.trans h)

private theorem natural_scalar_action
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Ring C] [Algebra K C] [Group H]
    {n : ℕ} {Q : QuadraticForm K V} {B : Basis (Fin n ⊕ Fin n) K V}
    {SO : Subgroup (V ≃ₗ[K] V)} {cliff : H →* C}
    (I : NaturalCoverInput n Q B SO cliff) (z : H) (hz : cliff z = -1) :
    ∀ v, (I.natural z).val v = v := by
  have hinv : cliff z⁻¹ = -1 := by
    have h : (-1 : C) * cliff z⁻¹ = 1 := by
      rw [← hz, ← map_mul, mul_inv_cancel, map_one]
    simpa only [neg_one_mul, neg_eq_iff_eq_neg] using h
  intro v
  apply I.iota_injective
  rw [I.vector_action, hz, hinv]
  simp

private theorem natural_coordinate_sign
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Ring C] [Algebra K C] [Group H]
    {n : ℕ} {Q : QuadraticForm K V} {B : Basis (Fin n ⊕ Fin n) K V}
    {SO : Subgroup (V ≃ₗ[K] V)} {cliff : H →* C}
    (I : NaturalCoverInput n Q B SO cliff)
    (a : doubledWeights n) (z : Subgroup.center H)
    (ha : I.centreEval (Multiplicative.ofAdd a) = z) (ε : K)
    (hz : ∀ v, (I.natural (z : H)).val v = ε • v) :
    ∀ i, (-1 : K) ^ a.val i = ε := by
  intro i
  have heq := congrArg (fun e : SO => e.val (B (Sum.inl i))) (I.cover_square a)
  rw [ha, hz, I.torus_left] at heq
  have h := congrArg (fun v : V => (B.repr v) (Sum.inl i)) heq
  simpa using h.symm

private theorem sum_coordinateVector {n : ℕ} (i : Fin n) :
    ∑ j, coordinateVector i j = 1 := by
  simp [coordinateVector]

private theorem sum_even_of_mem_rootLattice {n : ℕ} (u : Fin n → ℤ)
    (hu : u ∈ rootLattice n) : Even (∑ i, u i) := by
  induction hu using AddSubgroup.closure_induction with
  | mem v hv =>
      rcases hv with ⟨i, j, _, rfl | rfl⟩
      · simp [Pi.sub_apply, Finset.sum_sub_distrib, sum_coordinateVector]
      · simp [Pi.add_apply, Finset.sum_add_distrib, sum_coordinateVector]
  | zero => simp
  | add a b _ _ ha hb =>
      simpa only [Pi.add_apply, Finset.sum_add_distrib] using ha.add hb
  | neg a _ ha =>
      simpa only [Pi.neg_apply, Finset.sum_neg_distrib] using ha.neg

private theorem root_difference_mem {n : ℕ} (i j : Fin n) :
    coordinateVector i - coordinateVector j ∈ rootLattice n := by
  by_cases hij : i = j
  · subst j
    simpa only [sub_self] using (rootLattice n).zero_mem
  · exact AddSubgroup.subset_closure ⟨i, j, hij, Or.inl rfl⟩

private theorem root_sum_mem {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    coordinateVector i + coordinateVector j ∈ rootLattice n :=
  AddSubgroup.subset_closure ⟨i, j, hij, Or.inr rfl⟩

private theorem mem_rootLattice_of_sum_even {n : ℕ} (hn : 2 ≤ n)
    (u : Fin n → ℤ) (hu : Even (∑ i, u i)) : u ∈ rootLattice n := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hij : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  rcases hu with ⟨k, hk⟩
  have htwo : coordinateVector i0 + coordinateVector i0 ∈ rootLattice n := by
    have h := (rootLattice n).add_mem (root_sum_mem i0 i1 hij)
      (root_difference_mem i0 i1)
    convert h using 1 <;> abel
  have hs : (∑ i : Fin n, u i • (coordinateVector i - coordinateVector i0)) ∈
      rootLattice n := by
    exact (rootLattice n).sum_mem fun i _ =>
      (rootLattice n).zsmul_mem (root_difference_mem i i0) (u i)
  have hdecomp : (∑ i : Fin n, u i • (coordinateVector i - coordinateVector i0)) =
      u - (∑ i, u i) • coordinateVector i0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, zsmul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp [coordinateVector, Pi.single_apply, eq_comm]
  have h := (rootLattice n).add_mem hs ((rootLattice n).zsmul_mem htwo k)
  rw [hdecomp, hk, add_smul, smul_add] at h
  convert h using 1 <;> abel

private theorem rootLattice_iff_sum_even {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℤ) :
    u ∈ rootLattice n ↔ Even (∑ i, u i) :=
  ⟨sum_even_of_mem_rootLattice u, mem_rootLattice_of_sum_even hn u⟩

private theorem even_of_sign_one {K : Type*} [Field K] (hne : (-1 : K) ≠ 1)
    (a : ℤ) (ha : (-1 : K) ^ a = 1) : Even a := by
  by_contra h
  rw [neg_one_zpow_eq_ite, if_neg h] at ha
  exact hne ha

private theorem odd_of_sign_neg_one {K : Type*} [Field K] (hne : (-1 : K) ≠ 1)
    (a : ℤ) (ha : (-1 : K) ^ a = -1) : Odd a := by
  apply Int.not_even_iff_odd.mp
  intro h
  rw [h.neg_one_zpow] at ha
  exact hne ha.symm

private theorem scalar_numerator_parity {n : ℕ} {H : Type*} [Group H]
    (hn : 2 ≤ n)
    (τ : Multiplicative (doubledWeights n) →* Subgroup.center H)
    (hkernel : ∀ a : doubledWeights n, τ (Multiplicative.ofAdd a) = 1 ↔
      ∃ u : Fin n → ℤ, u ∈ rootLattice n ∧ ∀ i, a.val i = 2 * u i)
    (z : Subgroup.center H) (hz : z ≠ 1)
    (a : doubledWeights n) (ha : τ (Multiplicative.ofAdd a) = z)
    (heven : ∀ i, Even (a.val i)) :
    ∃ u : Fin n → ℤ, (∀ i, a.val i = 2 * u i) ∧ Odd (∑ i, u i) := by
  choose u hu using fun i => (even_iff_exists_two_mul.mp (heven i))
  refine ⟨u, hu, Int.not_even_iff_odd.mp ?_⟩
  intro hsum
  have hq := mem_rootLattice_of_sum_even hn u hsum
  have h := (hkernel a).mpr ⟨u, hq, hu⟩
  exact hz (ha.symm.trans h)

private theorem integral_scalar_exponent {n : ℕ} (a b : Fin n → ℤ)
    (ha : ∀ i, Even (a i)) (hb : ∀ i, Even (b i)) :
    ∃ k : ℤ, (∑ i, a i * b i) = 4 * k := by
  choose u hu using fun i => (even_iff_exists_two_mul.mp (ha i))
  choose v hv using fun i => (even_iff_exists_two_mul.mp (hb i))
  refine ⟨∑ i, u i * v i, ?_⟩
  simp_rw [hu, hv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem half_integral_volume_exponent {n : ℕ} (a b u : Fin n → ℤ)
    (ha : ∀ i, a i = 2 * u i) (hu : Odd (∑ i, u i))
    (hb : ∀ i, Odd (b i)) :
    ∃ k : ℤ, (∑ i, a i * b i) = 4 * k + 2 := by
  choose v hv using fun i => (odd_iff_exists_bit1.mp (hb i))
  rcases odd_iff_exists_bit1.mp hu with ⟨r, hr⟩
  refine ⟨(∑ i, u i * v i) + r, ?_⟩
  have hterm : ∀ i, a i * b i = 4 * (u i * v i) + 2 * u i := by
    intro i
    rw [ha i, hv i]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr]
  ring

private theorem exp_scalar_coordinate {n : ℕ} (i0 : Fin n) (s k : ℤ)
    (hs : s = 4 * k) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) / 4)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((Pi.single i0 (1 : ℝ)) ⬝ᵥ (Pi.single i0 (1 : ℝ)) : ℝ) : ℂ)) := by
  have hdot : (Pi.single i0 (1 : ℝ)) ⬝ᵥ (Pi.single i0 (1 : ℝ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨k - 1, ?_⟩
  rw [hs]
  push_cast
  ring

private theorem exp_volume_coordinate {n : ℕ} (i0 : Fin n) (s k : ℤ)
    (hs : s = 4 * k + 2) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) / 4)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((Pi.single i0 (1 : ℝ)) ⬝ᵥ (fun _ : Fin n => (1 / 2 : ℝ)) : ℝ) : ℂ)) := by
  have hdot : (Pi.single i0 (1 : ℝ)) ⬝ᵥ (fun _ : Fin n => (1 / 2 : ℝ)) = 1 / 2 := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨k, ?_⟩
  rw [hs]
  push_cast
  ring

private theorem actual_pairing_equations
    {K VD VP CD CP HD HP N : Type*} [Field K]
    [AddCommGroup VD] [Module K VD] [FiniteDimensional K VD]
    [AddCommGroup VP] [Module K VP] [FiniteDimensional K VP]
    [Ring CD] [Algebra K CD] [Ring CP] [Algebra K CP]
    [Group HD] [Group HP] [Group N]
    {n : ℕ} (hn : 2 ≤ n) (i0 : Fin n)
    (QD : QuadraticForm K VD) (QP : QuadraticForm K VP)
    (BD : Basis (Fin n ⊕ Fin n) K VD) (BP : Basis (Fin n ⊕ Fin n) K VP)
    (SOD : Subgroup (VD ≃ₗ[K] VD)) (SOP : Subgroup (VP ≃ₗ[K] VP))
    (cliffD : HD →* CD) (cliffP : HP →* CP)
    (ID : NaturalCoverInput n QD BD SOD cliffD)
    (IP : NaturalCoverInput n QP BP SOP cliffP)
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8)
    (zD : Subgroup.center HD) (hScalarD : cliffD (zD : HD) = -1)
    (iNZ : Subgroup.center N →* Subgroup.center HP)
    (z0 omega : Subgroup.center N)
    (hScalarP : cliffP (iNZ z0 : HP) = -1)
    (E : Basis (Fin (2 * n)) K VP)
    (hEUnit : ∀ i, QP (E i) = 1)
    (hEOrthogonal : ∀ i j, i ≠ j → QP (E i + E j) = 2)
    (volumeCoeff : Kˣ)
    (hVolume : cliffP (iNZ omega : HP) = algebraMap K CP (volumeCoeff : K) *
      (List.ofFn (fun i => IP.iota (E i))).prod)
    (FZ : Subgroup.center HD →* Subgroup.center HD)
    (finitePair : chargeQuotient FZ →* (Subgroup.center N →* ℂˣ))
    (pair : Subgroup.center HD →* (Subgroup.center N →* ℂˣ))
    (hDescent : pair = finitePair.comp (chargeMap FZ))
    (hCanonical : ∀ (a b : doubledWeights n) (z : Subgroup.center N),
      iNZ z = IP.centreEval (Multiplicative.ofAdd b) →
      (finitePair (chargeMap FZ (ID.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4))) :
    (pair zD z0 : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((Pi.single i0 (1 : ℝ)) ⬝ᵥ (Pi.single i0 (1 : ℝ)) : ℝ) : ℂ)) ∧
    (pair zD omega : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((Pi.single i0 (1 : ℝ)) ⬝ᵥ (fun _ : Fin n => (1 / 2 : ℝ)) : ℝ) : ℂ)) := by
  letI : Nontrivial CD := cover_algebra_nontrivial ID (by omega)
  have hnegK : (-1 : K) ≠ 1 := primitive_eight_neg_one_ne_one hζ
  have hnegCD : (-1 : CD) ≠ 1 := by
    intro h
    apply hnegK
    apply (algebraMap K CD).injective
    simpa only [map_neg, map_one] using h
  have hzD : zD ≠ 1 := by
    intro hz
    apply hnegCD
    calc
      (-1 : CD) = cliffD (zD : HD) := hScalarD.symm
      _ = 1 := by rw [hz]; exact cliffD.map_one
  rcases ID.centre_surjective zD with ⟨a, ha⟩
  rcases IP.centre_surjective (iNZ z0) with ⟨b0, hb0⟩
  rcases IP.centre_surjective (iNZ omega) with ⟨bOmega, hbOmega⟩
  have hDAction : ∀ v, (ID.natural (zD : HD)).val v = (1 : K) • v := by
    simpa only [one_smul] using natural_scalar_action ID (zD : HD) hScalarD
  have hPAction : ∀ v, (IP.natural (iNZ z0 : HP)).val v = (1 : K) • v := by
    simpa only [one_smul] using natural_scalar_action IP (iNZ z0 : HP) hScalarP
  have hOAction : ∀ v, (IP.natural (iNZ omega : HP)).val v = (-1 : K) • v := by
    simpa only [neg_one_smul] using
      IP.full_frame_rule E hEUnit hEOrthogonal (iNZ omega : HP) volumeCoeff hVolume
  have haEven : ∀ i, Even (a.val i) := fun i =>
    even_of_sign_one hnegK _ (natural_coordinate_sign ID a zD ha 1 hDAction i)
  have hbEven : ∀ i, Even (b0.val i) := fun i =>
    even_of_sign_one hnegK _ (natural_coordinate_sign IP b0 (iNZ z0) hb0 1 hPAction i)
  have hoOdd : ∀ i, Odd (bOmega.val i) := fun i =>
    odd_of_sign_neg_one hnegK _
      (natural_coordinate_sign IP bOmega (iNZ omega) hbOmega (-1) hOAction i)
  rcases scalar_numerator_parity hn ID.centreEval ID.centre_kernel zD hzD a ha haEven with
    ⟨u, hu, hsum⟩
  have hPair0 := hCanonical a b0 z0 hb0.symm
  have hPairOmega := hCanonical a bOmega omega hbOmega.symm
  rw [ha] at hPair0 hPairOmega
  have hPair0' : (pair zD z0 : ℂ) = Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (((∑ i, a.val i * b0.val i : ℤ) : ℂ) / 4)) := by
    simpa only [hDescent, MonoidHom.comp_apply] using hPair0
  have hPairOmega' : (pair zD omega : ℂ) = Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (((∑ i, a.val i * bOmega.val i : ℤ) : ℂ) / 4)) := by
    simpa only [hDescent, MonoidHom.comp_apply] using hPairOmega
  rcases integral_scalar_exponent a.val b0.val haEven hbEven with ⟨k0, hk0⟩
  rcases half_integral_volume_exponent a.val bOmega.val u hu hsum hoOdd with ⟨kO, hkO⟩
  exact ⟨hPair0'.trans (exp_scalar_coordinate i0 _ k0 hk0),
    hPairOmega'.trans (exp_volume_coordinate i0 _ kO hkO)⟩

open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
local instance : Fintype Classes := Fintype.ofFinite Classes

/-- The SAME original y0 field conclusion after deriving its two selected
central pairing equations from the actual natural-cover and finite-charge
square. The selected lift, positive Frobenius, character, trace and all other
original field-engine domains are unchanged. -/
theorem original_y0_natural_cover_given_field_le
    {D A : Type*} [Group D] [Group A]
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (F : D →* D) (sDual : D)
    (pDual : Subgroup.centralizer ({sDual} : Set D) →* A)
    (hLang : ∀ d : pDual.ker, ∃ correction : pDual.ker,
      ((correction : Subgroup.centralizer ({sDual} : Set D)) : D)⁻¹ *
          F ((correction : Subgroup.centralizer ({sDual} : Set D)) : D) =
        ((d : Subgroup.centralizer ({sDual} : Set D)) : D))
    (k : A) (reflection : D) (cParam : ℕ)
    (hk2 : k ^ 2 = 1)
    (hs4 : sDual ^ 4 = 1) (hs2 : cParam = 0 → sDual ^ 2 = 1)
    (hCentreWords : ∀ z : Subgroup.center N, ∃ a b : ℕ, z = z0 ^ a * omega ^ b)
    (p : ℕ) [Fact p.Prime] (rankS : ℕ)
    {KCharge : Type*} [Field KCharge] [ExpChar KCharge p]
    (fCharge : ℕ) (zetaCharge : KCharge)
    (hPrimitiveCharge : IsPrimitiveRoot zetaCharge 8) (hOddCharge : Odd (p ^ fCharge))
    {ACharge : Type*} [Ring ACharge] [Algebra KCharge ACharge]
    {HCharge : Type} [Group HCharge]
    (cliffCharge : HCharge →* ACharge) (hFaithfulCharge : Function.Injective cliffCharge)
    (zDualCharge : Subgroup.center HCharge) (hzDualCharge : zDualCharge ^ 2 = 1)
    (hScalarCharge : cliffCharge (zDualCharge : HCharge) = -1)
    (bCharge : HCharge) (uPlusCharge uZeroCharge : ACharge)
    (hLiftCharge : cliffCharge bCharge = uPlusCharge * uZeroCharge)
    (hPlusSquareCharge : uPlusCharge * uPlusCharge = 1)
    (hZeroSquareCharge : uZeroCharge * uZeroCharge = 1)
    (hPlusZeroCharge : uPlusCharge * uZeroCharge = -(uZeroCharge * uPlusCharge))
    (scalarFCharge : HCharge →* HCharge) (PhiCharge : ACharge →+* ACharge)
    (hIntertwineCharge : ∀ h : HCharge, cliffCharge (scalarFCharge h) = PhiCharge (cliffCharge h))
    (hCoefficientsCharge : ∀ t : KCharge,
      PhiCharge (algebraMap KCharge ACharge t) =
        algebraMap KCharge ACharge (iterateFrobenius KCharge p fCharge t))
    (hFPlusCharge : PhiCharge uPlusCharge = uPlusCharge)
    (hFZeroCharge : PhiCharge uZeroCharge = uZeroCharge)
    (TCharge : HCharge) (tailCharge : List ACharge)
    (hLiteralTCharge : cliffCharge TCharge = uZeroCharge * tailCharge.prod)
    (hPlusTailCharge : ∀ v ∈ tailCharge, uPlusCharge * v = -(v * uPlusCharge))
    (hZeroTailCharge : ∀ v ∈ tailCharge, uZeroCharge * v = -(v * uZeroCharge))
    (hFTailCharge : ∀ v ∈ tailCharge, PhiCharge v = v)
    (ECharge JCharge : Fin cParam → ACharge) (planeFactorsCharge : Fin cParam → HCharge)
    (hLiteralFactorsCharge : ∀ j : Fin cParam,
      cliffCharge (planeFactorsCharge j) = algebraMap KCharge ACharge
        ((zetaCharge + zetaCharge⁻¹)⁻¹) * (1 + ECharge j * JCharge j))
    (hPlusECharge : ∀ j : Fin cParam, uPlusCharge * ECharge j = -(ECharge j * uPlusCharge))
    (hZeroECharge : ∀ j : Fin cParam, uZeroCharge * ECharge j = -(ECharge j * uZeroCharge))
    (hPlusJCharge : ∀ j : Fin cParam, uPlusCharge * JCharge j = -(JCharge j * uPlusCharge))
    (hZeroJCharge : ∀ j : Fin cParam, uZeroCharge * JCharge j = -(JCharge j * uZeroCharge))
    (hFECharge : ∀ j : Fin cParam, PhiCharge (ECharge j) = ECharge j)
    (hFJCharge : ∀ j : Fin cParam, PhiCharge (JCharge j) = JCharge j)
    (xCharge : ℕ)
    (piSCCharge : HCharge →* D)
    (hPiScalarCharge : piSCCharge (zDualCharge : HCharge) = 1)
    (FqBarCharge : D →* D)
    (hCoverSquareCharge : ∀ h : HCharge,
      piSCCharge (scalarFCharge h) = FqBarCharge (piSCCharge h))
    (hProjectionCharge : piSCCharge (TCharge * (List.ofFn planeFactorsCharge).prod) = sDual)
    (hActualFCharge : F =
      ((MulAut.conj (piSCCharge bCharge)) ^ xCharge).toMonoidHom.comp
        (((MulAut.conj (piSCCharge bCharge)) ^
          ((rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp FqBarCharge))
    (MCharge : Fin (2 * rankS ^ 2) → ACharge)
    (firstCharge : Fin (2 * rankS ^ 2))
    (hZeroMCharge : uZeroCharge = MCharge firstCharge)
    (hMWordCharge : (List.ofFn MCharge).prod = uZeroCharge * tailCharge.prod)
    (hMSquareCharge : ∀ i, MCharge i * MCharge i = 1)
    (hESquareCharge : ∀ i, ECharge i * ECharge i = 1)
    (hJSquareCharge : ∀ i, JCharge i * JCharge i = 1)
    (hMMCharge : ∀ i j, i ≠ j → MCharge i * MCharge j = -(MCharge j * MCharge i))
    (hEECharge : ∀ i j, i ≠ j → ECharge i * ECharge j = -(ECharge j * ECharge i))
    (hJJCharge : ∀ i j, i ≠ j → JCharge i * JCharge j = -(JCharge j * JCharge i))
    (hEJCharge : ∀ i j, ECharge i * JCharge j = -(JCharge j * ECharge i))
    (hMECharge : ∀ i j, MCharge i * ECharge j = -(ECharge j * MCharge i))
    (hMJCharge : ∀ i j, MCharge i * JCharge j = -(JCharge j * MCharge i))
    (hPlusMCharge : ∀ i, uPlusCharge * MCharge i = -(MCharge i * uPlusCharge))
    (bPrimeCharge : HCharge)
    (hPrimeCharge : cliffCharge bPrimeCharge =
      uPlusCharge ^ (cParam % 2) * (List.ofFn JCharge).prod)
    (hReflectionCharge : reflection = piSCCharge bPrimeCharge)
    (pairCharge : Subgroup.center HCharge →* (Subgroup.center N →* ℂˣ))
    (hDualityCharge : ∀ z : Subgroup.center HCharge,
      (z : HCharge) =
        (((MulAut.conj bCharge) ^ (xCharge + (rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp scalarFCharge)
          (TCharge * (List.ofFn planeFactorsCharge).prod) * (TCharge * (List.ofFn planeFactorsCharge).prod)⁻¹ →
      chi.realization.centralCharacter = pairCharge z)
    {Dtilde : Type*} [Group Dtilde]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = sDual) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) [Finite R] (hR : ∀ x, x ∈ R ↔ Ftilde x = x)
    (hcommon : Monoid.exponent R = Monoid.exponent G)
    (T : Subgroup Dtilde) (hsT : sTilde ∈ T) (hkernelT : q.ker ≤ T)
    (isMaxSplit : Subgroup Dtilde → Prop) (hT : isMaxSplit T)
    (hTtransport : ∀ h : Dtilde, h ∈ R →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      isMaxSplit (T.map (MulAut.conj h).toMonoidHom))
    (hGM : ∀ T1 T2 : Subgroup Dtilde, isMaxSplit T1 → isMaxSplit T2 →
      ∃ cR : Dtilde, cR ∈ R ∧ cR ∈ Subgroup.centralizer ({sTilde} : Set Dtilde) ∧
        T1.map (MulAut.conj cR).toMonoidHom = T2)
    {LabelO LabelJ HO HJ : Type*} [Group HO] [Group HJ] [Finite HJ]
    (orthogonal : LabelO → Irr HO) (typeA : LabelJ → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (graph : LabelO → LabelO) (graphGroup : MulAut HO)
    (hGraph : ∀ v x, orthogonal (graph v) x = orthogonal v (graphGroup x))
    (dual : LabelJ → LabelJ) (hDual : ∀ j x, typeA (dual j) x = typeA j x⁻¹)
    (cusp : LabelO) (staircase : LabelJ)
    (hCuspGraph : ∀ x, orthogonal cusp (graphGroup x) = orthogonal cusp x)
    (hCuspRat : ∀ x, ∃ a : ℚ, orthogonal cusp x = (a : ℂ))
    (hStaircaseRat : ∀ x, ∃ a : ℚ, typeA staircase x = (a : ℂ))
    (coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → LabelO → LabelO)
    (coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → LabelJ → LabelJ)
    (coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hCoefficientO : ∀ t v x, orthogonal (coefficientO t v) x = t (orthogonal v x))
    (hCoefficientJ : ∀ t j x, typeA (coefficientJ t j) x = t (typeA j x))
    (hCoefficientTuple : ∀ t (v w : LabelO) (j : LabelJ),
      coefficientTuple t (v, w, j) = (coefficientO t v, coefficientO t w, coefficientJ t j))
    (transport : Dtilde → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hTransport : ∀ n : Dtilde, n ∈ R → n ∈ Subgroup.normalizer (T : Set Dtilde) →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj n).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      ∃ swap leftGraph rightGraph dualFlag : Bool, ∀ t : LabelO × LabelO × LabelJ,
        transport n t =
          (if leftGraph then graph (if swap then t.2.1 else t.1)
            else (if swap then t.2.1 else t.1),
           if rightGraph then graph (if swap then t.1 else t.2.1)
            else (if swap then t.1 else t.2.1),
           if dualFlag then dual t.2.2 else t.2.2))
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → LabelO × LabelO × LabelJ → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tauCoeff : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientTuple tau0 label))
    (hConjugation : ∀ t v n : Dtilde,
      t ∈ T → v ∈ T → t ∈ R → v ∈ R → n ∈ R →
      n ∈ Subgroup.normalizer (T : Set Dtilde) →
      Subgroup.centralizer ({t} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      Subgroup.centralizer ({v} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      n * t * n⁻¹ = v → ∀ label, character v (transport n label) = character t label)
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase))
    (rClass : Classes → G) (hr : ∀ cl, ConjClasses.mk (rClass cl) = cl.val)
    (Ac : Classes → Type) [∀ cl, Group (Ac cl)]
    (pc : ∀ cl, Multiplicative (evenSigns rankS) →* Ac cl)
    (Fc : ∀ cl, Ac cl →* Ac cl)
    (hc : ∀ cl, OriginalComponentInput (pc cl) (Fc cl))
    (c0 : Classes) (Drho : ℚ[X]) (Gamma : Classes → G → ℂ) (Y : Classes → ℂ)
    (hTaylor : characterInnerProduct
      (fun x => ∑ cl : Classes, (((Fc cl).eqLocus (MonoidHom.id (Ac cl))).index : ℂ) *
        star (Y cl) * Gamma cl x) rho =
          (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
    (hY : ∀ cl, Y cl = 1)
    (U : Classes → Subgroup G) (theta : ∀ cl, Irr (U cl))
    (ell : ∀ cl, U cl →* ℂˣ) (hTheta : ∀ cl x, theta cl x = (ell cl x : ℂ))
    (opp : Classes ≃ Classes)
    (hGGGR : ∀ cl, Gamma (opp cl) = inducedCharacterFunction (U cl) (theta cl))
    (hs : 2 ≤ rankS)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {factorsG factorsH c1 c2 num den : List (ℕ × ℚ)} {hookA : ℕ}
    (hCusp1 : OriginalCuspInput rankS 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput rankS 1 D2 O2 c2)
    (hHook : OriginalHookInput DA hookA num den)
    (hg : ValidFactors factorsG) (hh : ValidFactors factorsH)
    (hOG : OG = unitProduct factorsG) (hOH : OH = unitProduct factorsH)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (hUN : ∀ cl, U cl ≤ N) (hchi : Irr.LiesAbove N.subtype chi rho)
    {Fq : Type} [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq]
    (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1)
    (dim : ℕ) (pi : N →* (Matrix (Fin dim) (Fin dim) Fq)ˣ)
    (X : Classes → Matrix (Fin dim) (Fin dim) Fq)
    (hTrace : ∀ cl (x : U cl), (ell cl x : ℂ) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (X cl * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
          ((pi ⟨x.val, hUN cl x.property⟩).val)))))
    {VDual VPrimal : Type*}
    [AddCommGroup VDual] [Module KCharge VDual] [FiniteDimensional KCharge VDual]
    [AddCommGroup VPrimal] [Module KCharge VPrimal] [FiniteDimensional KCharge VPrimal]
    (QDual : QuadraticForm KCharge VDual) (QPrimal : QuadraticForm KCharge VPrimal)
    (BDual : Basis (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VDual)
    (BPrimal : Basis (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VPrimal)
    (SODual : Subgroup (VDual ≃ₗ[KCharge] VDual))
    (SOPrimal : Subgroup (VPrimal ≃ₗ[KCharge] VPrimal))
    (dualCover : NaturalCoverInput (2 * rankS ^ 2 + cParam) QDual BDual SODual cliffCharge)
    (toOriginalDual : SODual →* D)
    (hNaturalDualSquare : toOriginalDual.comp dualCover.natural = piSCCharge)
    {HPrimal APrimal : Type*} [Group HPrimal] [Ring APrimal] [Algebra KCharge APrimal]
    (cliffPrimal : HPrimal →* APrimal) (hCliffPrimal : Function.Injective cliffPrimal)
    (primalCover : NaturalCoverInput (2 * rankS ^ 2 + cParam) QPrimal BPrimal SOPrimal cliffPrimal)
    (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h : HPrimal, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
    (hPrimalScalar : cliffPrimal (iN (z0 : N)) = -1)
    (EPrimal : Basis (Fin (2 * (2 * rankS ^ 2 + cParam))) KCharge VPrimal)
    (hPrimalUnit : ∀ i, QPrimal (EPrimal i) = 1)
    (hPrimalOrthogonal : ∀ i j, i ≠ j → QPrimal (EPrimal i + EPrimal j) = 2)
    (volumeCoeff : KChargeˣ)
    (hPrimalVolume : cliffPrimal (iN (omega : N)) =
      algebraMap KCharge APrimal (volumeCoeff : KCharge) *
        (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod)
    (scalarInclusion : Fq →+* KCharge)
    (BTrace : Basis (Fin dim) KCharge VPrimal)
    (hNaturalTrace : ∀ (n : N) (j : Fin dim), (primalCover.natural (iN n)).val (BTrace j) =
      ∑ i : Fin dim, scalarInclusion ((pi n).val i j) • BTrace i)
    (FZCharge : Subgroup.center HCharge →* Subgroup.center HCharge)
    (hCentralFrobenius : ∀ z : Subgroup.center HCharge, (FZCharge z : HCharge) =
      (((MulAut.conj bCharge) ^
        (xCharge + (rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp
          scalarFCharge) (z : HCharge))
    (rootFDual rootFPrimal : doubledWeights (2 * rankS ^ 2 + cParam) →+
      doubledWeights (2 * rankS ^ 2 + cParam))
    (hRootFDual : ∀ a : doubledWeights (2 * rankS ^ 2 + cParam),
      FZCharge (dualCover.centreEval (Multiplicative.ofAdd a)) =
        dualCover.centreEval (Multiplicative.ofAdd (rootFDual a)))
    (hRootFPrimal : ∀ b : doubledWeights (2 * rankS ^ 2 + cParam),
      FPrimal (primalCover.centreEval (Multiplicative.ofAdd b) : HPrimal) =
        (primalCover.centreEval (Multiplicative.ofAdd (rootFPrimal b)) : HPrimal))
    (hRootFAdjoint : ∀ a b : doubledWeights (2 * rankS ^ 2 + cParam),
      (∑ i, (rootFDual a).val i * b.val i) = ∑ i, a.val i * (rootFPrimal b).val i)
    (finitePair : chargeQuotient FZCharge →* (Subgroup.center N →* ℂˣ))
    (hPairDescent : pairCharge = finitePair.comp (chargeMap FZCharge))
    (hCanonicalPairing : ∀ (a b : doubledWeights (2 * rankS ^ 2 + cParam))
      (z : Subgroup.center N),
      iNZ z = primalCover.centreEval (Multiplicative.ofAdd b) →
      (finitePair (chargeMap FZCharge
          (dualCover.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4))) :
    chi.field ≤ cyclotomicField p := by
  let n : ℕ := 2 * rankS ^ 2 + cParam
  have hn : 2 ≤ n := by
    dsimp [n]
    have hmul := Nat.mul_le_mul hs hs
    nlinarith
  let i0 : Fin n := ⟨0, by omega⟩
  have hScalarPrimal : cliffPrimal (iNZ z0 : HPrimal) = -1 := by
    rw [hCentreInclusion]
    exact hPrimalScalar
  have hVolumePrimal : cliffPrimal (iNZ omega : HPrimal) =
      algebraMap KCharge APrimal (volumeCoeff : KCharge) *
        (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod := by
    rw [hCentreInclusion]
    exact hPrimalVolume
  have hCoords := actual_pairing_equations hn i0 QDual QPrimal BDual BPrimal SODual SOPrimal
    cliffCharge cliffPrimal dualCover primalCover zetaCharge hPrimitiveCharge
    zDualCharge hScalarCharge iNZ z0 omega hScalarPrimal EPrimal
    hPrimalUnit hPrimalOrthogonal volumeCoeff hVolumePrimal FZCharge
    finitePair pairCharge hPairDescent hCanonicalPairing
  exact OddDOriginalY0ReflectionOnlyGivenFieldR67.original_y0_reflection_only_given_field_le
    (G := G)
    (Classes := Classes)
    (D := D)
    (A := A)
    (N := N)
    (chi := chi)
    (z0 := z0)
    (omega := omega)
    (hz02 := hz02)
    (hz0ne := hz0ne)
    (F := F)
    (sDual := sDual)
    (pDual := pDual)
    (hLang := hLang)
    (k := k)
    (reflection := reflection)
    (cParam := cParam)
    (hk2 := hk2)
    (hs4 := hs4)
    (hs2 := hs2)
    (hCentreWords := hCentreWords)
    (HCharge := HCharge)
    (zDualCharge := zDualCharge)
    (hzDualCharge := hzDualCharge)
    (TCharge := TCharge)
    (scalarFCharge := scalarFCharge)
    (xCharge := xCharge)
    (pairCharge := pairCharge)
    (nCharge := n)
    (coordIndex := i0)
    (hCoordZeroCharge := hCoords.1)
    (hCoordOmegaCharge := hCoords.2)
    (hDualityCharge := hDualityCharge)
    (Dtilde := Dtilde)
    (Ftilde := Ftilde)
    (q := q)
    (hfixedLift := hfixedLift)
    (hkernelCentral := hkernelCentral)
    (sTilde := sTilde)
    (hqs := hqs)
    (hFsTilde := hFsTilde)
    (R := R)
    (hR := hR)
    (hcommon := hcommon)
    (T := T)
    (hsT := hsT)
    (hkernelT := hkernelT)
    (isMaxSplit := isMaxSplit)
    (hT := hT)
    (hTtransport := hTtransport)
    (hGM := hGM)
    (LabelO := LabelO)
    (LabelJ := LabelJ)
    (HO := HO)
    (HJ := HJ)
    (orthogonal := orthogonal)
    (typeA := typeA)
    (hOrthogonal := hOrthogonal)
    (hTypeA := hTypeA)
    (graph := graph)
    (graphGroup := graphGroup)
    (hGraph := hGraph)
    (dual := dual)
    (hDual := hDual)
    (cusp := cusp)
    (staircase := staircase)
    (hCuspGraph := hCuspGraph)
    (hCuspRat := hCuspRat)
    (hStaircaseRat := hStaircaseRat)
    (coefficientO := coefficientO)
    (coefficientJ := coefficientJ)
    (coefficientTuple := coefficientTuple)
    (hCoefficientO := hCoefficientO)
    (hCoefficientJ := hCoefficientJ)
    (hCoefficientTuple := hCoefficientTuple)
    (transport := transport)
    (hTransport := hTransport)
    (lineEquiv := lineEquiv)
    (character := character)
    (hG := hG)
    (hN := hN)
    (hcomplex := hcomplex)
    (hSV := hSV)
    (hConjugation := hConjugation)
    (hCentral := hCentral)
    (rho := rho)
    (hrho := hrho)
    (rClass := rClass)
    (hr := hr)
    (rankS := rankS)
    (Ac := Ac)
    (pc := pc)
    (Fc := Fc)
    (hc := hc)
    (c0 := c0)
    (Drho := Drho)
    (Gamma := Gamma)
    (Y := Y)
    (hTaylor := hTaylor)
    (hY := hY)
    (U := U)
    (theta := theta)
    (ell := ell)
    (hTheta := hTheta)
    (opp := opp)
    (hGGGR := hGGGR)
    (hs := hs)
    (D1 := D1)
    (D2 := D2)
    (DA := DA)
    (OG := OG)
    (OH := OH)
    (O1 := O1)
    (O2 := O2)
    (factorsG := factorsG)
    (factorsH := factorsH)
    (c1 := c1)
    (c2 := c2)
    (num := num)
    (den := den)
    (hookA := hookA)
    (hCusp1 := hCusp1)
    (hCusp2 := hCusp2)
    (hHook := hHook)
    (hg := hg)
    (hh := hh)
    (hOG := hOG)
    (hOH := hOH)
    (hJordan := hJordan)
    (hUN := hUN)
    (hchi := hchi)
    (p := p)
    (Fq := Fq)
    (psi := psi)
    (hpsi := hpsi)
    (dim := dim)
    (pi := pi)
    (X := X)
    (hTrace := hTrace)
    (KCharge := KCharge)
    (ACharge := ACharge)
    (fCharge := fCharge)
    (zetaCharge := zetaCharge)
    (hPrimitiveCharge := hPrimitiveCharge)
    (hOddCharge := hOddCharge)
    (cliffCharge := cliffCharge)
    (hFaithfulCharge := hFaithfulCharge)
    (hScalarCharge := hScalarCharge)
    (bCharge := bCharge)
    (uPlusCharge := uPlusCharge)
    (uZeroCharge := uZeroCharge)
    (hLiftCharge := hLiftCharge)
    (hPlusSquareCharge := hPlusSquareCharge)
    (hZeroSquareCharge := hZeroSquareCharge)
    (hPlusZeroCharge := hPlusZeroCharge)
    (PhiCharge := PhiCharge)
    (hIntertwineCharge := hIntertwineCharge)
    (hCoefficientsCharge := hCoefficientsCharge)
    (hFPlusCharge := hFPlusCharge)
    (hFZeroCharge := hFZeroCharge)
    (tailCharge := tailCharge)
    (hLiteralTCharge := hLiteralTCharge)
    (hPlusTailCharge := hPlusTailCharge)
    (hZeroTailCharge := hZeroTailCharge)
    (hFTailCharge := hFTailCharge)
    (ECharge := ECharge)
    (JCharge := JCharge)
    (planeFactorsCharge := planeFactorsCharge)
    (hLiteralFactorsCharge := hLiteralFactorsCharge)
    (hPlusECharge := hPlusECharge)
    (hZeroECharge := hZeroECharge)
    (hPlusJCharge := hPlusJCharge)
    (hZeroJCharge := hZeroJCharge)
    (hFECharge := hFECharge)
    (hFJCharge := hFJCharge)
    (piSCCharge := piSCCharge)
    (hPiScalarCharge := hPiScalarCharge)
    (FqBarCharge := FqBarCharge)
    (hCoverSquareCharge := hCoverSquareCharge)
    (hProjectionCharge := hProjectionCharge)
    (hActualFCharge := hActualFCharge)
    (MCharge := MCharge)
    (firstCharge := firstCharge)
    (hZeroMCharge := hZeroMCharge)
    (hMWordCharge := hMWordCharge)
    (hMSquareCharge := hMSquareCharge)
    (hESquareCharge := hESquareCharge)
    (hJSquareCharge := hJSquareCharge)
    (hMMCharge := hMMCharge)
    (hEECharge := hEECharge)
    (hJJCharge := hJJCharge)
    (hEJCharge := hEJCharge)
    (hMECharge := hMECharge)
    (hMJCharge := hMJCharge)
    (hPlusMCharge := hPlusMCharge)
    (bPrimeCharge := bPrimeCharge)
    (hPrimeCharge := hPrimeCharge)
    (hReflectionCharge := hReflectionCharge)

end Feit.OddDOriginalY0NaturalCoverPairingR67
