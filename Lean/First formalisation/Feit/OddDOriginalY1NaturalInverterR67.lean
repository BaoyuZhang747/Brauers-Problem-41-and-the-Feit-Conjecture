import Feit.OddDOriginalY0RationalInverterR66
import Feit.OddDOriginalRationalPowerR57
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The actual exchanged equal-cusp natural representatives.  The two sign
blocks and the ordered planes are the SAME orthonormal basis as in the
Clifford parameter.  The uniform even-word covering rule is the standard
Clifford-to-orthogonal action, not an equation for a selected inverter.
Only the nonexceptional y=1 branch is concluded.  Spin fixedness, selected
regular lifts, torus/Jordan/trace attachments and the exceptional charge
branch are not inferred. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalY1NaturalInverterR67
open scoped BigOperators
open Module

abbrev Index (s c : ℕ) := (Fin (2 * s ^ 2) × Bool) ⊕ (Fin c × Bool)

private def swapIndex (s c : ℕ) : Equiv.Perm (Index s c) :=
  Equiv.sumCongr
    (Equiv.prodCongrRight (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true))
    (Equiv.refl _)

private def planeSign {s c : ℕ} : Index s c → ℕ
  | .inr (_, true) => 1
  | _ => 0

private theorem swapIndex_apply {s c : ℕ} (i : Fin (2 * s ^ 2)) (b : Bool) :
    swapIndex s c (.inl (i, b)) = .inl (i, !b) := by
  cases b <;> simp [swapIndex]

private theorem swapIndex_plane {s c : ℕ} (j : Fin c) (b : Bool) :
    swapIndex s c (.inr (j, b)) = .inr (j, b) := rfl

private theorem swap_det {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s c : ℕ} (B : Basis (Index s c) K V) :
    LinearMap.det (B.equiv B (swapIndex s c)).toLinearMap = 1 := by
  classical
  have hs : Equiv.Perm.sign (swapIndex s c) = 1 := by
    simp only [swapIndex, Equiv.Perm.sign_sumCongr,
      Equiv.Perm.sign_prodCongrRight, Equiv.Perm.sign_swap (by decide : false ≠ true),
      Equiv.Perm.sign_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_one]
    rw [pow_mul]
    norm_num
  have hp : (B.equiv B (swapIndex s c)).toLinearMap ∘ B = B ∘ swapIndex s c := by
    funext i
    exact B.equiv_apply i B (swapIndex s c)
  have hd := B.det_comp (B.equiv B (swapIndex s c)).toLinearMap B
  rw [hp, B.det.map_perm, hs] at hd
  simpa only [B.det_self, mul_one, one_smul] using hd.symm

/- Source-only helper for the actual y1 natural-inverter host.
   Host imports must expose Basis, LinearEquiv automorphismGroup,
   List.prod/sum, and the ordinary scalar-action and natural-power lemmas.
   No separate module installation or native invocation is authorized here. -/
private theorem reflection_word_apply
    {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq I]
    (B : Module.Basis I K V) (r : I → (V ≃ₗ[K] V))
    (h : ∀ i j, r i (B j) = ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (L : List I) (j : I) :
    (L.map r).prod (B j) =
      ((-1 : K) ^ ((L.map (fun i => if i = j then 1 else 0)).sum)) • B j := by
  induction L with
  | nil =>
      simp
  | cons i L ih =>
      change r i ((L.map r).prod (B j)) =
        ((-1 : K) ^ ((if i = j then 1 else 0) +
          (L.map (fun i => if i = j then 1 else 0)).sum)) • B j
      rw [ih, LinearEquiv.map_smul, h i j, smul_smul]
      rw [pow_add, mul_comm]

private theorem fixed_signed_basis {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : Basis I K V) (SO : Subgroup (V ≃ₗ[K] V))
    (σ : K →+* K) (σV : V →ₛₗ[σ] V) (hB : ∀ i, σV (B i) = B i)
    (Fq : SO →* SO)
    (hFq : ∀ t : SO, ∀ v : V, (Fq t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (t : SO) (e : I → I) (n : I → ℕ)
    (ht : ∀ i, (t : V ≃ₗ[K] V) (B i) = ((-1 : K) ^ n i) • B (e i)) : Fq t = t := by
  apply Subtype.ext
  apply B.ext'
  intro i
  have he := hFq t (B i)
  rw [hB i, ht, map_smulₛₗ, map_pow, map_neg, map_one, hB] at he
  exact he.trans (ht i).symm

/-- The literal original natural-basis calculation supplies the existing R57
representative theorem.  All Frobenius maps and both covering maps belong to
the SAME selected natural/dual parameter. -/
theorem original_y1_natural_rational_inverter
    {K : Type*} [Field K] (p f : ℕ) [ExpChar K p]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8) (hq : Odd (p ^ f))
    (s c : ℕ) (first : Fin (2 * s ^ 2)) (hc : 0 < c)
    {V : Type*} [AddCommGroup V] [Module K V]
    (B : Basis (Index s c) K V) (Q : QuadraticForm K V)
    (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (hPermQ : ∀ e : Equiv.Perm (Index s c), ∀ v, Q (B.equiv B e v) = Q v)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    {A : Type*} [Ring A] [Algebra K A] (iota : V →ₗ[K] A)
    (hIota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    {H : Type*} [Group H] (cliff : H →* A) (hCliff : Function.Injective cliff)
    (zDual : Subgroup.center H) (hScalar : cliff (zDual : H) = -1)
    (natCover : H →* SO)
    (hNatural : ∀ b : H, ∀ v : V,
      iota ((natCover b : V ≃ₗ[K] V) v) = cliff b * iota v * cliff (b⁻¹))
    (hEvenWord : ∀ word : List (Index s c), ∀ b : H, Even word.length →
      cliff b = (word.map (fun i => iota (B i))).prod →
      (natCover b : V ≃ₗ[K] V) = (word.map reflection).prod)
    (b T bPrime : H) (R : Fin c → H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true))))
    (hT : cliff T = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hPrime : cliff bPrime = iota (B (.inl (first, false))) ^ (c % 2) *
      (List.ofFn (fun j => iota (B (.inr (j, true))))).prod)
    (hFactor : ∀ j, cliff (R j) = algebraMap K A ((ζ + ζ⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (FqSpin : H →* H) (Phi : A →+* A)
    (hPhiScalar : ∀ u : K, Phi (algebraMap K A u) = algebraMap K A (u ^ (p ^ f)))
    (hPhiBasis : ∀ i, Phi (iota (B i)) = iota (B i))
    (hCliffF : ∀ u, cliff (FqSpin u) = Phi (cliff u))
    (σ : K →+* K) (hσ : ∀ u, σ u = u ^ (p ^ f))
    (σV : V →ₛₗ[σ] V) (hσB : ∀ i, σV (B i) = B i)
    (FqNat : SO →* SO)
    (hFqNat : ∀ t : SO, ∀ v : V,
      (FqNat t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (hCoverF : ∀ u, natCover (FqSpin u) = FqNat (natCover u))
    (tNat : SO)
    (hS : natCover (T * (List.ofFn R).prod) = tNat)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true)))
    (hSE : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, false))) = -B (.inr (j, true)))
    (hSJ : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, true))) = B (.inr (j, false)))
    {D : Type*} [Group D] (pi : SO →* D)
    (hPiMinus : ∀ z : SO, (∀ v : V, (z : V ≃ₗ[K] V) v = -v) → pi z = 1)
    (sDual : D) (hParameter : pi tNat = sDual)
    (x : ℕ) (tau : Bool) (hCuspidal : tau.toNat % 2 = (s + c) % 2)
    (hcase : c % 2 = 0 ∨ tau = true)
    (F0Nat FNat : SO →* SO) (F : D →* D) :
    let P := reflection (.inl (first, false))
    let W : SO := ⟨B.equiv B (swapIndex s c),
      (hSO _).mpr ⟨hPermQ (swapIndex s c), swap_det B⟩⟩
    let k := natCover b
    let h := natCover bPrime
    let g := h * W
    let r := ((p ^ f - 1) / 2) % 2
    ∀ (hF0 : ∀ z : SO, (F0Nat z : V ≃ₗ[K] V) =
        (P ^ tau.toNat * (k : V ≃ₗ[K] V) ^ (s ^ 2 * r)) *
          (FqNat z : V ≃ₗ[K] V) *
          (P ^ tau.toNat * (k : V ≃ₗ[K] V) ^ (s ^ 2 * r))⁻¹)
      (hF : ∀ z : SO, FNat z = (k ^ x * g) * F0Nat z * (k ^ x * g)⁻¹)
      (hFDual : ∀ z, pi (FNat z) = F (pi z)),
      ∃ inverter : D, F inverter = inverter ∧
        inverter * sDual * inverter⁻¹ = sDual⁻¹ := by
  intro P W k h g r hF0 hF hFDual
  classical
  let M := reflection (.inl (first, true))
  let L : V ≃ₗ[K] V := (List.ofFn (fun j : Fin c => reflection (.inr (j, true)))).prod
  let k0 : V ≃ₗ[K] V := P * M
  let h0 : V ≃ₗ[K] V := P ^ (c % 2) * L
  let g0 : V ≃ₗ[K] V := h0 * (W : V ≃ₗ[K] V)
  have hPapply (i : Index s c) : P (B i) =
      if i = .inl (first, false) then -B i else B i := by
    by_cases hi : i = .inl (first, false)
    · subst i; simp [P, hReflection]
    · simp [P, hReflection, hi, Ne.symm hi]
  have hMapply (i : Index s c) : M (B i) =
      if i = .inl (first, true) then -B i else B i := by
    by_cases hi : i = .inl (first, true)
    · subst i; simp [M, hReflection]
    · simp [M, hReflection, hi, Ne.symm hi]
  have hLblock (i : Fin (2 * s ^ 2)) (u : Bool) :
      L (B (.inl (i, u))) = B (.inl (i, u)) := by
    have he := reflection_word_apply B reflection hReflection
      (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inl (i, u))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hLE (j : Fin c) : L (B (.inr (j, false))) = B (.inr (j, false)) := by
    have he := reflection_word_apply B reflection hReflection
      (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inr (j, false))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hLJ (j : Fin c) : L (B (.inr (j, true))) = -B (.inr (j, true)) := by
    have he := reflection_word_apply B reflection hReflection
      (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inr (j, true))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hWblock (i : Fin (2 * s ^ 2)) (u : Bool) :
      (W : V ≃ₗ[K] V) (B (.inl (i, u))) = B (.inl (i, !u)) := by
    change B.equiv B (swapIndex s c) (B (.inl (i, u))) = _
    rw [B.equiv_apply, swapIndex_apply]
  have hWplane (j : Fin c) (u : Bool) : (W : V ≃ₗ[K] V) (B (.inr (j, u))) = B (.inr (j, u)) := by
    change B.equiv B (swapIndex s c) (B (.inr (j, u))) = _
    rw [B.equiv_apply, swapIndex_plane]
  have hWL : Commute (W : V ≃ₗ[K] V) L := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · cases u <;> simp [LinearEquiv.mul_apply, hLblock, hWblock]
    · cases u <;> simp [LinearEquiv.mul_apply, hLE, hLJ, hWplane]
  have hGword : g0 = P ^ (c % 2) * (W : V ≃ₗ[K] V) * L := by
    change (P ^ (c % 2) * L) * (W : V ≃ₗ[K] V) = _
    rw [mul_assoc, hWL.eq.symm, ← mul_assoc]
  have hKval : (k : V ≃ₗ[K] V) = k0 := by
    have he := hEvenWord [.inl (first, false), .inl (first, true)] b
      (by norm_num) (by simpa using hB)
    simpa [k, k0, P, M] using he
  let primeWord : List (Index s c) :=
    List.replicate (c % 2) (.inl (first, false)) ++
      List.ofFn (fun j : Fin c => .inr (j, true))
  have hPrimeEven : Even primeWord.length := by
    rw [Nat.even_iff]
    simp only [primeWord, List.length_append, List.length_replicate, List.length_ofFn]
    omega
  have hPrimeWord : cliff bPrime = (primeWord.map (fun i => iota (B i))).prod := by
    simpa only [primeWord, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_ofFn, Function.comp_def] using hPrime
  have hHval : (h : V ≃ₗ[K] V) = h0 := by
    have he := hEvenWord primeWord bPrime hPrimeEven hPrimeWord
    simpa only [h, primeWord, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_ofFn, Function.comp_def, h0, P, L] using he
  have hGval : (g : V ≃ₗ[K] V) = g0 := by
    change (h : V ≃ₗ[K] V) * (W : V ≃ₗ[K] V) = g0
    rw [hHval]
  have hk2GL : k0 ^ 2 = 1 := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · cases u <;> by_cases hi : i = first <;>
        simp [k0, pow_two, LinearEquiv.mul_apply, hPapply, hMapply, hi]
    · cases u <;> simp [k0, pow_two, LinearEquiv.mul_apply, hPapply, hMapply]
  have hh2GL : h0 ^ 2 = 1 := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        by_cases hi : i = first <;>
        simp [h0, pow_two, he, LinearEquiv.mul_apply, hPapply, hLblock, hi]
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        simp [h0, pow_two, he, LinearEquiv.mul_apply, hPapply, hLE, hLJ]
  have hW2 : W ^ 2 = 1 := by
    apply Subtype.ext
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩) <;> cases u <;>
      simp [pow_two, LinearEquiv.mul_apply, hWblock, hWplane]
  have hkgGL : Commute k0 g0 := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        by_cases hi : i = first <;>
        simp [k0, g0, h0, he, LinearEquiv.mul_apply, hPapply, hMapply,
          hLblock, hWblock, hi]
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        simp [k0, g0, h0, he, LinearEquiv.mul_apply, hPapply, hMapply,
          hLE, hLJ, hWplane]
  have hg2GL : g0 ^ 2 = k0 ^ (c % 2) := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        by_cases hi : i = first <;>
        simp [k0, g0, h0, he, pow_two, LinearEquiv.mul_apply, hPapply, hMapply,
          hLblock, hWblock, hi]
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        simp [k0, g0, h0, he, pow_two, LinearEquiv.mul_apply, hPapply, hMapply,
          hLE, hLJ, hWplane]
  have hPH : Commute P h0 := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        by_cases hi : i = first <;>
        simp [h0, he, LinearEquiv.mul_apply, hPapply, hLblock, hi]
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        simp [h0, he, LinearEquiv.mul_apply, hPapply, hLE, hLJ]
  have hPgMove : P * g0 = (k0 * g0) * P := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        by_cases hi : i = first <;>
        simp [k0, g0, h0, he, LinearEquiv.mul_apply, hPapply, hMapply,
          hLblock, hWblock, hi]
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        simp [k0, g0, h0, he, LinearEquiv.mul_apply, hPapply, hMapply,
          hLE, hLJ, hWplane]
  have hPg : P * g0 * P⁻¹ = k0 * g0 := (mul_inv_eq_iff_eq_mul).mpr hPgMove
  have hk2 : k ^ 2 = 1 := by
    apply Subtype.ext
    change (k : V ≃ₗ[K] V) ^ 2 = 1
    rw [hKval]
    exact hk2GL
  have hkg : Commute k g := by
    apply Subtype.ext
    change (k : V ≃ₗ[K] V) * (g : V ≃ₗ[K] V) =
      (g : V ≃ₗ[K] V) * (k : V ≃ₗ[K] V)
    rw [hKval, hGval]
    exact hkgGL
  have hg2 : g ^ 2 = k ^ c := by
    rw [pow_eq_pow_mod c hk2]
    apply Subtype.ext
    change (g : V ≃ₗ[K] V) ^ 2 = (k : V ≃ₗ[K] V) ^ (c % 2)
    rw [hGval, hKval]
    exact hg2GL
  have hh2 : h * h = 1 := by
    apply Subtype.ext
    change (h : V ≃ₗ[K] V) * (h : V ≃ₗ[K] V) = 1
    rw [hHval, ← pow_two]
    exact hh2GL
  have hWinv : W⁻¹ = W := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hW2)
  have hhg : h * g * h⁻¹ = g⁻¹ := by
    change h * (h * W) * h⁻¹ = (h * W)⁻¹
    calc
      h * (h * W) * h⁻¹ = (h * h) * W * h⁻¹ := by group
      _ = W * h⁻¹ := by rw [hh2, one_mul]
      _ = (h * W)⁻¹ := by rw [mul_inv_rev, hWinv]


  let hSign (i : Index s c) : ℕ :=
    if i = .inl (first, false) then c % 2 else planeSign i
  have hHapply : ∀ i, (h : V ≃ₗ[K] V) (B i) = ((-1 : K) ^ hSign i) • B i := by
    intro i
    change (h : V ≃ₗ[K] V) (B i) = _
    rw [hHval]
    rcases i with ⟨i, u⟩ | ⟨j, u⟩
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        by_cases hi : i = first <;>
        simp [hSign, planeSign, h0, he, LinearEquiv.mul_apply, hPapply, hLblock, hi]
    · rcases Nat.mod_two_eq_zero_or_one c with he | he <;> cases u <;>
        simp [hSign, planeSign, h0, he, LinearEquiv.mul_apply, hPapply, hLE, hLJ]
  have hGapply : ∀ i, (g : V ≃ₗ[K] V) (B i) =
      ((-1 : K) ^ hSign (swapIndex s c i)) • B (swapIndex s c i) := by
    intro i
    change (h : V ≃ₗ[K] V) ((W : V ≃ₗ[K] V) (B i)) = _
    change (h : V ≃ₗ[K] V) (B.equiv B (swapIndex s c) (B i)) = _
    rw [B.equiv_apply]
    exact hHapply _
  have hFqh : FqNat h = h :=
    fixed_signed_basis B SO σ σV hσB FqNat hFqNat h id hSign hHapply
  have hFqg : FqNat g = g :=
    fixed_signed_basis B SO σ σV hσB FqNat hFqNat g (swapIndex s c)
      (fun i => hSign (swapIndex s c i)) hGapply
  have hScalarInv : cliff ((zDual : H)⁻¹) = -1 := by
    have he : (-1 : A) * cliff ((zDual : H)⁻¹) = 1 := by
      rw [← hScalar, ← map_mul, mul_inv_cancel, map_one]
    calc
      cliff ((zDual : H)⁻¹) = -((-1 : A) * cliff ((zDual : H)⁻¹)) := by simp
      _ = -1 := by rw [he]
  have hNatScalar : natCover (zDual : H) = 1 := by
    apply Subtype.ext
    ext v
    apply hIota
    rw [hNatural, hScalar, hScalarInv]
    simp
  let F0aux := (MulAut.conj (natCover b) ^ (s ^ 2 * r)).toMonoidHom.comp FqNat
  let Faux := (MulAut.conj (natCover b) ^ 0).toMonoidHom.comp F0aux
  have hOld := OddDOriginalY0RationalInverterR66.original_y0_rational_inverter
    p f ζ hζ hq cliff hCliff zDual hScalar s c first
    (iota (B (.inl (first, false))))
    (fun i => iota (B (.inl (i, true))))
    (fun j => iota (B (.inr (j, false))))
    (fun j => iota (B (.inr (j, true))))
    (hSquare _) (fun i => hSquare _) (fun j => hSquare _) (fun j => hSquare _)
    (fun i j hij => hAnti _ _ (by simpa using hij))
    (fun i j hij => hAnti _ _ (by simpa using hij))
    (fun i j hij => hAnti _ _ (by simpa using hij))
    (fun i j => hAnti _ _ (by simp))
    (fun i j => hAnti _ _ (by simp))
    (fun i j => hAnti _ _ (by simp))
    (fun i => hAnti _ _ (by simp))
    (fun j => hAnti _ _ (by simp))
    (fun j => hAnti _ _ (by simp))
    b T bPrime R hB hT hPrime hFactor FqSpin Phi hCliffF
    (hPhiBasis _) (fun j => hPhiBasis _) natCover hNatScalar FqNat hCoverF
    0 Faux tNat hS rfl
  have hkh : Commute k h := hOld.1.symm
  have hinvNat : h * tNat * h⁻¹ = tNat⁻¹ := hOld.2.2.2
  have hinverts : pi h * sDual * (pi h)⁻¹ = sDual⁻¹ := by
    simpa only [map_mul, map_inv, hParameter] using congrArg pi hinvNat
  have hkhGL : Commute k0 h0 := by
    have he := congrArg (fun z : SO => (z : V ≃ₗ[K] V)) hkh.eq
    change (k : V ≃ₗ[K] V) * (h : V ≃ₗ[K] V) =
      (h : V ≃ₗ[K] V) * (k : V ≃ₗ[K] V) at he
    change k0 * h0 = h0 * k0
    simpa only [hKval, hHval] using he
  have hF0h : F0Nat h = h := by
    apply Subtype.ext
    rw [hF0, hFqh, hKval, hHval]
    have he : Commute (P ^ tau.toNat * k0 ^ (s ^ 2 * r)) h0 :=
      (hPH.pow_left tau.toNat).mul_left (hkhGL.pow_left (s ^ 2 * r))
    rw [he.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hF0g : F0Nat g = k ^ tau.toNat * g := by
    apply Subtype.ext
    change (F0Nat g : V ≃ₗ[K] V) = (k : V ≃ₗ[K] V) ^ tau.toNat * (g : V ≃ₗ[K] V)
    rw [hF0, hFqg, hKval, hGval]
    have he : k0 ^ (s ^ 2 * r) * g0 * (k0 ^ (s ^ 2 * r))⁻¹ = g0 := by
      rw [(hkgGL.pow_left (s ^ 2 * r)).eq, mul_assoc, mul_inv_cancel, mul_one]
    cases tau with
    | false => simpa using he
    | true =>
      simp only [Bool.toNat_true, pow_one]
      calc
        (P * k0 ^ (s ^ 2 * r)) * g0 * (P * k0 ^ (s ^ 2 * r))⁻¹ =
            P * (k0 ^ (s ^ 2 * r) * g0 * (k0 ^ (s ^ 2 * r))⁻¹) * P⁻¹ := by group
        _ = P * g0 * P⁻¹ := by rw [he]
        _ = k0 * g0 := hPg
  have hAntiS : ∀ v : V, (g : V ≃ₗ[K] V) ((tNat : V ≃ₗ[K] V) v) =
      -((tNat : V ≃ₗ[K] V) ((g : V ≃ₗ[K] V) v)) := by
    have he : (g : V ≃ₗ[K] V).toLinearMap.comp (tNat : V ≃ₗ[K] V).toLinearMap =
        -((tNat : V ≃ₗ[K] V).toLinearMap.comp (g : V ≃ₗ[K] V).toLinearMap) := by
      apply B.ext
      rintro (⟨i, u⟩ | ⟨j, u⟩)
      · cases u <;> rcases Nat.mod_two_eq_zero_or_one c with he | he <;>
          by_cases hi : i = first <;>
          simp [LinearMap.comp_apply, hGapply, swapIndex_apply, hSign, planeSign,
            hSPlus, hSMinus, he, hi]
      · cases u <;> rcases Nat.mod_two_eq_zero_or_one c with he | he <;>
          simp [LinearMap.comp_apply, hGapply, swapIndex_plane, hSign, planeSign,
            hSE, hSJ, he]
    intro v
    exact congrArg (fun l : V →ₗ[K] V => l v) he
  let minusSO : SO := g * tNat * g⁻¹ * tNat⁻¹
  have hMinusSO : ∀ v : V, (minusSO : V ≃ₗ[K] V) v = -v := by
    intro v
    change (g : V ≃ₗ[K] V) ((tNat : V ≃ₗ[K] V)
      ((g⁻¹ : V ≃ₗ[K] V) ((tNat⁻¹ : V ≃ₗ[K] V) v))) = -v
    rw [hAntiS]
    simp
  have hcentral : Commute (pi g) sDual := by
    have he := hPiMinus minusSO hMinusSO
    change pi (g * tNat * g⁻¹ * tNat⁻¹) = 1 at he
    simp only [map_mul, map_inv, hParameter] at he
    have hcj : pi g * sDual * (pi g)⁻¹ = sDual := mul_inv_eq_one.mp he
    exact (mul_inv_eq_iff_eq_mul).mp hcj
  have hcase' : c % 2 = 0 ∨ true = false ∨ tau = true := by
    rcases hcase with he | ht
    · exact Or.inl he
    · exact Or.inr (Or.inr ht)
  obtain ⟨u, hFu, hui⟩ := OddDOriginalRationalPowerR57.original_rational_inverter
    F0Nat FNat pi k g h sDual x c true tau hk2 hkg hg2 hF0h hF0g
    (fun z => by simpa using hF z) hkh hhg hinverts hcentral hcase'
  exact ⟨pi u, (hFDual u).symm.trans (congrArg pi hFu), hui⟩

end Feit.OddDOriginalY1NaturalInverterR67
