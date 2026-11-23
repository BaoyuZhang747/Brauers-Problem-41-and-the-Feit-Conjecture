import Feit.OddDOriginalY0OrderedSpinProjectionR69
import Feit.OddDOriginalY0RationalInverterR66
import Mathlib.Tactic.NoncommRing

/-! The original y=0, tau=0 block-swap discrepancy, on the SAME dual
orthonormal Clifford model. The natural swap belongs to the literal special
orthogonal carrier because its quadratic form and determinant are computed.
Only uniform geometric Spin-to-SO surjectivity is used. No rational Spin
surjectivity, selected commutator, self-twist or packet conclusion is assumed.
The construction includes c=0. It does not identify tau with the whole-form bit.
The later rational regular-cover and central-distinction adapters are separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Module
namespace Feit.OddDOriginalY0DualComponentWordsR69

local macro "cachedSwap" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1NaturalInverterR67
    `Feit.OddDOriginalY1NaturalInverterR67.swapIndex)).raw⟩
local macro "cachedSwapDet" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1NaturalInverterR67
    `Feit.OddDOriginalY1NaturalInverterR67.swap_det)).raw⟩
local macro "cachedReflectionWord" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1NaturalInverterR67
    `Feit.OddDOriginalY1NaturalInverterR67.reflection_word_apply)).raw⟩
local macro "cachedCommuteProd" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0RationalInverterR66
    `Feit.OddDOriginalY0RationalInverterR66.hprime_commute_prod)).raw⟩
local macro "cachedPairSquare" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0RationalInverterR66
    `Feit.OddDOriginalY0RationalInverterR66.hprime_pair_square)).raw⟩
local macro "cachedPairCommute" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0RationalInverterR66
    `Feit.OddDOriginalY0RationalInverterR66.hprime_pair_commute)).raw⟩
local macro "cachedEvenSquare" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0RationalInverterR66
    `Feit.OddDOriginalY0RationalInverterR66.even_word_square)).raw⟩

abbrev Index (s c : ℕ) := (Fin (2 * s ^ 2) × Bool) ⊕ (Fin c × Bool)

/-- The literal exchange of the two equal blocks, fixing the ordered planes. -/
def swapIndex (s c : ℕ) : Equiv.Perm (Index s c) := cachedSwap s c

private theorem swap_block {s c : ℕ} (i : Fin (2 * s ^ 2)) (b : Bool) :
    swapIndex s c (.inl (i, b)) = .inl (i, !b) := by
  cases b <;> rfl

private theorem swap_plane {s c : ℕ} (j : Fin c) (b : Bool) :
    swapIndex s c (.inr (j, b)) = .inr (j, b) := rfl

private theorem swap_quadratic
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s c : ℕ} (B : Basis (Index s c) K V) (Q : QuadraticForm K V)
    (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2) (v : V) :
    Q (B.equiv B (swapIndex s c) v) = Q v := by
  classical
  have hc (i : Index s c) :
      (B.coord (swapIndex s c i)).comp (B.equiv B (swapIndex s c)).toLinearMap =
        B.coord i := by
    apply B.ext
    intro j
    simp [LinearMap.comp_apply, Basis.equiv_apply, Basis.coord_apply,
      Finsupp.single_apply, (swapIndex s c).injective.eq_iff]
  have hv (i : Index s c) :
      B.repr (B.equiv B (swapIndex s c) v) (swapIndex s c i) = B.repr v i :=
    congrArg (fun f : V →ₗ[K] K => f v) (hc i)
  rw [hQ, hQ]
  calc
    (∑ i, (B.repr (B.equiv B (swapIndex s c) v) i) ^ 2) =
        ∑ i, (B.repr (B.equiv B (swapIndex s c) v) (swapIndex s c i)) ^ 2 :=
      (Equiv.sum_comp (swapIndex s c) _).symm
    _ = ∑ i, (B.repr v i) ^ 2 := by simp only [hv]

/-- The swap in the SAME special orthogonal group, with membership derived. -/
def blockSwap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s c : ℕ} (B : Basis (Index s c) K V) (Q : QuadraticForm K V)
    (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1) : SO :=
  ⟨B.equiv B (swapIndex s c), (hSO _).mpr
    ⟨swap_quadratic B Q hQ, cachedSwapDet B⟩⟩

private def cliffConj {K C H : Type*} [Field K] [Ring C] [Algebra K C]
    [Group H] (cliff : H →* C) (g : H) : C →ₐ[K] C where
  toFun x := cliff g * x * cliff g⁻¹
  map_zero' := by simp
  map_one' := by simp only [mul_one, ← map_mul, mul_inv_cancel, map_one]
  map_add' x y := by noncomm_ring
  map_mul' x y := by
    have hc : cliff g⁻¹ * cliff g = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    calc
      cliff g * (x * y) * cliff g⁻¹ =
          cliff g * x * (cliff g⁻¹ * cliff g) * y * cliff g⁻¹ := by rw [hc]; noncomm_ring
      _ = (cliff g * x * cliff g⁻¹) * (cliff g * y * cliff g⁻¹) := by noncomm_ring
  commutes' a := by
    rw [(Algebra.commutes a (cliff g)).symm]
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

private theorem scalar_word {K C I : Type*} [Field K] [Ring C] [Algebra K C]
    (a : I → K) (v : I → C) (L : List I) :
    (L.map (fun i => algebraMap K C (a i) * v i)).prod =
      algebraMap K C (L.map a).prod * (L.map v).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, ih, map_mul]
    calc
      (algebraMap K C (a i) * v i) *
          (algebraMap K C (L.map a).prod * (L.map v).prod) =
          algebraMap K C (a i) * (v i * algebraMap K C (L.map a).prod) *
            (L.map v).prod := by simp only [mul_assoc]
      _ = algebraMap K C (a i) * (algebraMap K C (L.map a).prod * v i) *
            (L.map v).prod := by rw [(Algebra.commutes (L.map a).prod (v i)).symm]
      _ = _ := by simp only [mul_assoc]

private theorem pair_word {C I : Type*} [Monoid C]
    (w r : I → C) (L : List I) (h : ∀ i j, r i * w j = w j * r i) :
    (L.map (fun i => w i * r i)).prod = (L.map w).prod * (L.map r).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hc := cachedCommuteProd (r i) (L.map w) (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact h i j)
    simp only [List.map_cons, List.prod_cons, ih]
    calc
      (w i * r i) * ((L.map w).prod * (L.map r).prod) =
          w i * (r i * (L.map w).prod) * (L.map r).prod := by simp only [mul_assoc]
      _ = w i * ((L.map w).prod * r i) * (L.map r).prod := by rw [hc]
      _ = _ := by simp only [mul_assoc]

private theorem plane_factor {K C : Type*} [Field K] [Ring C] [Algebra K C]
    (a : K) (w : C) (hw : w * w = -1) :
    algebraMap K C a * (1 - w) = (-w) * (algebraMap K C a * (1 + w)) := by
  calc
    algebraMap K C a * (1 - w) = algebraMap K C a * ((-w) * (1 + w)) := by
      congr 1
      rw [mul_add, mul_one, neg_mul, hw]
      noncomm_ring
    _ = (-w) * (algebraMap K C a * (1 + w)) := by
      rw [← mul_assoc, Algebra.commutes a (-w), mul_assoc]

/-- The SAME original block-swap lift has the original central discrepancy.
The two c-parity factors are derived and cancel, including when c=0.
Geometric lifting is uniform over the actual dual natural cover; rational
lifting and the distinctness of central images in a regular cover are not concluded. -/
theorem original_block_swap_spin_discrepancy
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H]
    (s c : ℕ) (first : Fin (2 * s ^ 2)) (B : Basis (Index s c) K V)
    (Q : QuadraticForm K V) (hQ : ∀ v, Q v = ∑ i, (B.repr v i) ^ 2)
    (iota : V →ₗ[K] C) (hiota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    (cliff : H →* C) (hCliff : Function.Injective cliff)
    (SO : Subgroup (V ≃ₗ[K] V))
    (hSO : ∀ e : V ≃ₗ[K] V,
      e ∈ SO ↔ (∀ v, Q (e v) = Q v) ∧ LinearMap.det e.toLinearMap = 1)
    (natural : H →* SO) (hOnto : Function.Surjective natural)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (z omega : Subgroup.center H) (hScalar : cliff (z : H) = -1)
    (bPrime Tminus Tplus : H) (R : Fin c → H)
    (zeta : K) (hZeta : IsPrimitiveRoot zeta 8)
    (hPrime : cliff bPrime = iota (B (.inl (first, false))) ^ (c % 2) *
      (List.ofFn (fun j => iota (B (.inr (j, true))))).prod)
    (hMinus : cliff Tminus = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hPlus : cliff Tplus = (List.ofFn (fun i => iota (B (.inl (i, false))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (hVolume : cliff (omega : H) = cliff Tplus * cliff Tminus *
      (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod) :
    let W : SO := blockSwap B Q hQ SO hSO
    let gNat : SO := natural bPrime * W
    let S : H := Tminus * (List.ofFn R).prod
    ∃ gSpin : H, natural gSpin = gNat ∧
      gSpin * Tminus * gSpin⁻¹ = (z : H) ^ c * Tplus ∧
      cliff (gSpin * (List.ofFn R).prod * gSpin⁻¹) =
        algebraMap K C ((-1 : K) ^ c) *
          (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod *
          cliff (List.ofFn R).prod ∧
      gSpin * S * gSpin⁻¹ = (z : H) ^ (s ^ 2) * (omega : H) * S := by
  classical
  dsimp only
  let W : SO := blockSwap B Q hQ SO hSO
  let gNat : SO := natural bPrime * W
  obtain ⟨gSpin, hgSpin⟩ := hOnto gNat
  let Phi : C →ₐ[K] C := cliffConj cliff gSpin
  let v : Index s c → C := fun i => iota (B i)
  let w : Fin c → C := fun j => v (.inr (j, false)) * v (.inr (j, true))
  let sig : ℕ → C := fun n => algebraMap K C ((-1 : K) ^ n)
  have hsig (n : ℕ) : sig n * sig n = 1 := by
    dsimp [sig]
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsigComm (n : ℕ) (x : C) : sig n * x = x * sig n :=
    Algebra.commutes ((-1 : K) ^ n) x
  have hPhi (h : H) : Phi (cliff h) = cliff (gSpin * h * gSpin⁻¹) := by
    change cliff gSpin * cliff h * cliff gSpin⁻¹ = cliff (gSpin * h * gSpin⁻¹)
    rw [map_mul, map_mul]
  let P := reflection (.inl (first, false))
  let L := (List.ofFn (fun j : Fin c => reflection (.inr (j, true)))).prod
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
  have hPrimeNat : (natural bPrime).val = P ^ (c % 2) * L := by
    simpa only [primeWord, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_ofFn, Function.comp_def, P, L] using
      hEvenWord primeWord bPrime hPrimeEven hPrimeWord
  have hPapply (i : Index s c) :
      P (B i) = if i = .inl (first, false) then -B i else B i := by
    by_cases hi : i = .inl (first, false)
    · subst i; simp [P, hReflection]
    · simp [P, hReflection, hi, Ne.symm hi]
  have hLblock (i : Fin (2 * s ^ 2)) (b : Bool) : L (B (.inl (i, b))) = B (.inl (i, b)) := by
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using
      cachedReflectionWord B reflection hReflection
        (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inl (i, b))
  have hLE (j : Fin c) : L (B (.inr (j, false))) = B (.inr (j, false)) := by
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using
      cachedReflectionWord B reflection hReflection
        (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inr (j, false))
  have hLJ (j : Fin c) : L (B (.inr (j, true))) = -B (.inr (j, true)) := by
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using
      cachedReflectionWord B reflection hReflection
        (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inr (j, true))
  have hWblock (i : Fin (2 * s ^ 2)) (b : Bool) :
      W.val (B (.inl (i, b))) = B (.inl (i, !b)) := by
    exact (B.equiv_apply (.inl (i, b)) B (swapIndex s c)).trans (congrArg B (swap_block i b))
  have hWplane (j : Fin c) (b : Bool) : W.val (B (.inr (j, b))) = B (.inr (j, b)) :=
    B.equiv_apply (.inr (j, b)) B (swapIndex s c)
  have hGminus (i : Fin (2 * s ^ 2)) :
      gNat.val (B (.inl (i, true))) =
        (if i = first then (-1 : K) ^ (c % 2) else 1) • B (.inl (i, false)) := by
    change (natural bPrime).val (W.val (B (.inl (i, true)))) = _
    rw [hPrimeNat, hWblock]
    rcases Nat.mod_two_eq_zero_or_one c with he | he <;> by_cases hi : i = first <;>
      simp [he, LinearEquiv.mul_apply, hLblock, hPapply, hi]
  have hGE (j : Fin c) : gNat.val (B (.inr (j, false))) = B (.inr (j, false)) := by
    change (natural bPrime).val (W.val (B (.inr (j, false)))) = _
    rw [hPrimeNat, hWplane]
    rcases Nat.mod_two_eq_zero_or_one c with he | he <;>
      simp [he, LinearEquiv.mul_apply, hLE, hPapply]
  have hGJ (j : Fin c) : gNat.val (B (.inr (j, true))) = -B (.inr (j, true)) := by
    change (natural bPrime).val (W.val (B (.inr (j, true)))) = _
    rw [hPrimeNat, hWplane]
    rcases Nat.mod_two_eq_zero_or_one c with he | he <;>
      simp [he, LinearEquiv.mul_apply, hLJ, hPapply]
  have hPhiBasis (i : Index s c) : Phi (v i) = iota (gNat.val (B i)) := by
    change cliff gSpin * iota (B i) * cliff gSpin⁻¹ = _
    rw [← hNatural, hgSpin]
  have hPhiMinus (i : Fin (2 * s ^ 2)) :
      Phi (v (.inl (i, true))) =
        algebraMap K C (if i = first then (-1 : K) ^ (c % 2) else 1) * v (.inl (i, false)) := by
    rw [hPhiBasis, hGminus, map_smul, Algebra.smul_def]
  have hPhiT : Phi (cliff Tminus) = sig c * cliff Tplus := by
    have he := scalar_word
      (fun i : Fin (2 * s ^ 2) => if i = first then (-1 : K) ^ (c % 2) else 1)
      (fun i => v (.inl (i, false))) (List.ofFn id)
    simp only [List.map_ofFn, Function.comp_def, id_eq] at he
    have hc : (-1 : K) ^ (c % 2) = (-1 : K) ^ c := by
      symm
      exact pow_eq_pow_mod c (by norm_num : (-1 : K) ^ 2 = 1)
    calc
      Phi (cliff Tminus) =
          (List.ofFn (fun i => Phi (v (.inl (i, true))))).prod := by
        rw [hMinus, map_list_prod, List.map_ofFn]
        rfl
      _ = (List.ofFn (fun i =>
          algebraMap K C (if i = first then (-1 : K) ^ (c % 2) else 1) *
            v (.inl (i, false)))).prod := by simp only [hPhiMinus]
      _ = algebraMap K C
          (List.ofFn (fun i : Fin (2 * s ^ 2) =>
            if i = first then (-1 : K) ^ (c % 2) else 1)).prod *
          (List.ofFn (fun i => v (.inl (i, false)))).prod := he
      _ = sig c * cliff Tplus := by
        simp only [List.prod_ofFn, Fintype.prod_ite_eq', hc]
        rw [hPlus]
  have hPhiW (j : Fin c) : Phi (w j) = -w j := by
    dsimp only [w]
    rw [map_mul, hPhiBasis, hPhiBasis, hGE, hGJ, map_neg, mul_neg]
  have hwSq (j : Fin c) : w j * w j = -1 :=
    cachedPairSquare _ _ (hSquare _) (hSquare _) (hAnti _ _ (by simp))
  have hPhiR (j : Fin c) : Phi (cliff (R j)) = (-w j) * cliff (R j) := by
    rw [hR]
    change Phi (algebraMap K C ((zeta + zeta⁻¹)⁻¹) * (1 + w j)) =
      (-w j) * (algebraMap K C ((zeta + zeta⁻¹)⁻¹) * (1 + w j))
    rw [map_mul, Phi.commutes, map_add, map_one, hPhiW]
    simpa only [sub_eq_add_neg] using
      (plane_factor ((zeta + zeta⁻¹)⁻¹) (w j) (hwSq j))
  have hWW (i j : Fin c) : w i * w j = w j * w i := by
    by_cases hij : i = j
    · subst j; rfl
    have he := cachedPairCommute (v (.inr (i, false))) (v (.inr (i, true)))
      (v (.inr (j, false))) (hAnti _ _ (by simp [hij])) (hAnti _ _ (by simp))
    have hj := cachedPairCommute (v (.inr (i, false))) (v (.inr (i, true)))
      (v (.inr (j, true))) (hAnti _ _ (by simp)) (hAnti _ _ (by simp [hij]))
    change w i * (v (.inr (j, false)) * v (.inr (j, true))) = _
    rw [← mul_assoc, he, mul_assoc, hj]
    simp only [w, mul_assoc]
  have hRW (i j : Fin c) : cliff (R i) * w j = w j * cliff (R i) := by
    rw [hR]
    change (algebraMap K C ((zeta + zeta⁻¹)⁻¹) * (1 + w i)) * w j =
      w j * (algebraMap K C ((zeta + zeta⁻¹)⁻¹) * (1 + w i))
    calc
      _ = algebraMap K C ((zeta + zeta⁻¹)⁻¹) * ((1 + w i) * w j) := by rw [mul_assoc]
      _ = algebraMap K C ((zeta + zeta⁻¹)⁻¹) * (w j * (1 + w i)) := by
        simp only [add_mul, one_mul, mul_add, mul_one, hWW i j]
      _ = (algebraMap K C ((zeta + zeta⁻¹)⁻¹) * w j) * (1 + w i) := by
        exact (mul_assoc (algebraMap K C ((zeta + zeta⁻¹)⁻¹))
          (w j) (1 + w i)).symm
      _ = (w j * algebraMap K C ((zeta + zeta⁻¹)⁻¹)) * (1 + w i) := by
        rw [Algebra.commutes ((zeta + zeta⁻¹)⁻¹) (w j)]
      _ = _ := by rw [mul_assoc]
  have hPhiProd : Phi (cliff (List.ofFn R).prod) =
      sig c * (List.ofFn w).prod * cliff (List.ofFn R).prod := by
    have hs := scalar_word (fun _ : Fin c => (-1 : K))
      (fun j => w j * cliff (R j)) (List.ofFn id)
    simp only [List.map_ofFn, Function.comp_def, id_eq, map_neg, map_one,
      neg_one_mul, ← neg_mul] at hs
    have hp := pair_word w (fun j => cliff (R j)) (List.ofFn id) hRW
    simp only [List.map_ofFn, Function.comp_def, id_eq] at hp
    calc
      Phi (cliff (List.ofFn R).prod) =
          (List.ofFn (fun j => Phi (cliff (R j)))).prod := by
        rw [map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn]
        rfl
      _ = (List.ofFn (fun j => (-w j) * cliff (R j))).prod := by simp only [hPhiR]
      _ = sig c * (List.ofFn (fun j => w j * cliff (R j))).prod := by
        simpa only [List.prod_ofFn, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, sig] using hs
      _ = sig c * ((List.ofFn w).prod * (List.ofFn (fun j => cliff (R j))).prod) := by rw [hp]
      _ = sig c * (List.ofFn w).prod * cliff (List.ofFn R).prod := by
        rw [map_list_prod, List.map_ofFn, mul_assoc]
        rfl
  have hT2 : cliff Tminus * cliff Tminus = sig (s ^ 2) := by
    rw [hMinus]
    have he : (List.ofFn (fun i => v (.inl (i, true)))).prod *
        (List.ofFn (fun i => v (.inl (i, true)))).prod =
          algebraMap K C ((-1 : K) ^ (s ^ 2)) :=
      cachedEvenSquare (s ^ 2)
      (List.ofFn (fun i => v (.inl (i, true)))) (by simp)
      (by intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hSquare _)
      (by apply List.pairwise_ofFn.mpr; intro i j hij; exact hAnti _ _ (by simpa using ne_of_lt hij))
    exact he
  have hWT (j : Fin c) : w j * cliff Tminus = cliff Tminus * w j := by
    rw [hMinus]
    exact cachedCommuteProd (w j) (List.ofFn (fun i => v (.inl (i, true)))) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact cachedPairCommute _ _ _ (hAnti _ _ (by simp)) (hAnti _ _ (by simp)))
  have hWprodT : (List.ofFn w).prod * cliff Tminus = cliff Tminus * (List.ofFn w).prod := by
    symm
    exact cachedCommuteProd (cliff Tminus) (List.ofFn w) (by
      intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact (hWT j).symm)
  have hTconj : gSpin * Tminus * gSpin⁻¹ = (z : H) ^ c * Tplus := by
    apply hCliff
    rw [← hPhi, hPhiT, map_mul, map_pow, hScalar]
    simp only [sig, map_pow, map_neg, map_one]
  refine ⟨gSpin, hgSpin, hTconj, ?_, ?_⟩
  · rw [← hPhi]
    exact hPhiProd
  · apply hCliff
    rw [← hPhi, map_mul, map_mul, hPhiT, hPhiProd]
    have hleft : (sig c * cliff Tplus) *
        (sig c * (List.ofFn w).prod * cliff (List.ofFn R).prod) =
        cliff Tplus * (List.ofFn w).prod * cliff (List.ofFn R).prod := by
      calc
        _ = (sig c * (cliff Tplus * sig c)) *
            (List.ofFn w).prod * cliff (List.ofFn R).prod := by simp only [mul_assoc]
        _ = (sig c * (sig c * cliff Tplus)) *
            (List.ofFn w).prod * cliff (List.ofFn R).prod := by rw [← hsigComm]
        _ = _ := by rw [← mul_assoc, hsig, one_mul]
    rw [hleft]
    simp only [map_mul, map_pow, hScalar, hVolume]
    have hz : (-1 : C) ^ (s ^ 2) = sig (s ^ 2) := by
      simp only [sig, map_pow, map_neg, map_one]
    rw [hz]
    change cliff Tplus * (List.ofFn w).prod * cliff (List.ofFn R).prod =
      sig (s ^ 2) * (cliff Tplus * cliff Tminus * (List.ofFn w).prod) *
        (cliff Tminus * cliff (List.ofFn R).prod)
    symm
    calc
      _ = sig (s ^ 2) * cliff Tplus * cliff Tminus *
          ((List.ofFn w).prod * cliff Tminus) * cliff (List.ofFn R).prod := by simp only [mul_assoc]
      _ = sig (s ^ 2) * cliff Tplus * cliff Tminus *
          (cliff Tminus * (List.ofFn w).prod) * cliff (List.ofFn R).prod := by rw [hWprodT]
      _ = sig (s ^ 2) * cliff Tplus * (cliff Tminus * cliff Tminus) *
          (List.ofFn w).prod * cliff (List.ofFn R).prod := by simp only [mul_assoc]
      _ = sig (s ^ 2) * cliff Tplus * sig (s ^ 2) *
          (List.ofFn w).prod * cliff (List.ofFn R).prod := by rw [hT2]
      _ = cliff Tplus * (sig (s ^ 2) * sig (s ^ 2)) *
          (List.ofFn w).prod * cliff (List.ofFn R).prod := by
        rw [hsigComm (s ^ 2) (cliff Tplus)]
        simp only [mul_assoc]
      _ = _ := by rw [hsig, mul_one]

end Feit.OddDOriginalY0DualComponentWordsR69
