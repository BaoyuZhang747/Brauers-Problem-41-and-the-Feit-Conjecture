import Feit.OddDOriginalY0DualComponentWordsR69

/-! Original y=0, tau=0 natural rational representatives in the SAME dual model.
The geometric Spin witness and all four word clauses are retained from one
accepted parent call. Signed basis actions derive the natural k/g relations
and fixedness under the constructed Frobenius twists. The scalar quotient rule
is uniform; no selected fixedness, centralization or component outcome is an
input. The construction permits c=0, keeps the whole-form bit distinct from tau,
and proves the matrix statements for every class label x. The later cuspidal
interpretation, actual dual-model population, regular lifts, four central
distinctions, labels, selftwists and Reg-to-Inn application remain separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Module
namespace Feit.OddDOriginalY0RationalComponentRepresentativesR69
open OddDOriginalY0DualComponentWordsR69

local macro "cachedReflectionWord" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1NaturalInverterR67
    `Feit.OddDOriginalY1NaturalInverterR67.reflection_word_apply)).raw⟩

private def planeSign {s c : ℕ} : Index s c → ℕ
  | .inr (_, true) => 1
  | _ => 0

private theorem swap_block {s c : ℕ} (i : Fin (2 * s ^ 2)) (b : Bool) :
    swapIndex s c (.inl (i, b)) = .inl (i, !b) := by
  cases b <;> rfl

private theorem swap_plane {s c : ℕ} (j : Fin c) (b : Bool) :
    swapIndex s c (.inr (j, b)) = .inr (j, b) := rfl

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

private theorem conj_pow_fixed {G : Type*} [Group G]
    (k t : G) (hkt : Commute k t) (n : ℕ) : (MulAut.conj k ^ n) t = t := by
  have hp : MulAut.conj (k ^ n) = MulAut.conj k ^ n := map_pow _ _ _
  rw [← hp, MulAut.conj_apply, (hkt.pow_left n).eq,
    mul_assoc, mul_inv_cancel, mul_one]

theorem original_y0_rational_component_representatives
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
      (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod)
    (b : H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true))))
    (p f : ℕ) [ExpChar K p] (hq : Odd (p ^ f))
    (σ : K →+* K) (hσ : ∀ u, σ u = u ^ (p ^ f))
    (σV : V →ₛₗ[σ] V) (hσB : ∀ i, σV (B i) = B i)
    (FqNat : SO →* SO)
    (hFqNat : ∀ t : SO, ∀ v : V,
      (FqNat t : V ≃ₗ[K] V) (σV v) = σV ((t : V ≃ₗ[K] V) v))
    (tNat : SO)
    (hSPlus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, false))) = B (.inl (i, false)))
    (hSMinus : ∀ i, (tNat : V ≃ₗ[K] V) (B (.inl (i, true))) = -B (.inl (i, true)))
    (hSE : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, false))) = -B (.inr (j, true)))
    (hSJ : ∀ j, (tNat : V ≃ₗ[K] V) (B (.inr (j, true))) = B (.inr (j, false)))
    {D : Type*} [Group D] (pi : SO →* D)
    (hPiMinus : ∀ z : SO, (∀ v : V, (z : V ≃ₗ[K] V) v = -v) → pi z = 1)
    (x : ℕ) :
    let W : SO := blockSwap B Q hQ SO hSO
    let kNat : SO := natural b
    let gNat : SO := natural bPrime * W
    let S : H := Tminus * (List.ofFn R).prod
    let r : ℕ := ((p ^ f - 1) / 2) % 2
    let F0Nat : SO →* SO := (MulAut.conj kNat ^ (s ^ 2 * r)).toMonoidHom.comp FqNat
    let FNat : SO →* SO := (MulAut.conj kNat ^ x).toMonoidHom.comp F0Nat
    let sDual : D := pi tNat
    ∀ (Fdual : D →* D) (hFDual : ∀ t : SO, pi (FNat t) = Fdual (pi t)),
    ∃ gSpin : H, natural gSpin = gNat ∧
      gSpin * Tminus * gSpin⁻¹ = (z : H) ^ c * Tplus ∧
      cliff (gSpin * (List.ofFn R).prod * gSpin⁻¹) =
        algebraMap K C ((-1 : K) ^ c) *
          (List.ofFn (fun j => iota (B (.inr (j, false))) * iota (B (.inr (j, true))))).prod *
          cliff (List.ofFn R).prod ∧
      gSpin * S * gSpin⁻¹ = (z : H) ^ (s ^ 2) * (omega : H) * S ∧
      natural S = tNat ∧ (pi.comp natural) S = sDual ∧
      kNat ^ 2 = 1 ∧ Commute kNat gNat ∧ gNat ^ 2 = kNat ^ c ∧
      FNat kNat = kNat ∧ FNat gNat = gNat ∧
      Commute (pi kNat) sDual ∧ Commute (pi gNat) sDual ∧
      Fdual (pi kNat) = pi kNat ∧ Fdual (pi gNat) = pi gNat := by
  intro W kNat gNat S r F0Nat FNat sDual Fdual hFDual
  classical
  obtain ⟨gSpin, hgSpin, hgMinus, hgPlanes, hgS⟩ :=
    original_block_swap_spin_discrepancy s c first B Q hQ iota hiota
      hSquare hAnti cliff hCliff SO hSO natural hOnto hNatural reflection
      hReflection hEvenWord z omega hScalar bPrime Tminus Tplus R zeta hZeta
      hPrime hMinus hPlus hR hVolume
  have hprojection := OddDOriginalY0OrderedSpinProjectionR69.original_ordered_spin_projection
    s c B iota hiota hSquare hAnti cliff SO natural hNatural reflection
    hReflection hEvenWord Tminus R zeta hZeta hMinus hR tNat
    hSPlus hSMinus hSE hSJ pi (pi.comp natural) rfl (pi tNat) rfl
  let P := reflection (.inl (first, false))
  let h : SO := natural bPrime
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
    have he := cachedReflectionWord B reflection hReflection
      (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inl (i, u))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hLE (j : Fin c) : L (B (.inr (j, false))) = B (.inr (j, false)) := by
    have he := cachedReflectionWord B reflection hReflection
      (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inr (j, false))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hLJ (j : Fin c) : L (B (.inr (j, true))) = -B (.inr (j, true)) := by
    have he := cachedReflectionWord B reflection hReflection
      (List.ofFn (fun j : Fin c => (.inr (j, true) : Index s c))) (.inr (j, true))
    simpa [L, List.map_ofFn, Function.comp_def, List.sum_ofFn] using he
  have hWblock (i : Fin (2 * s ^ 2)) (u : Bool) :
      (W : V ≃ₗ[K] V) (B (.inl (i, u))) = B (.inl (i, !u)) := by
    change B.equiv B (swapIndex s c) (B (.inl (i, u))) = _
    rw [B.equiv_apply, swap_block]
  have hWplane (j : Fin c) (u : Bool) : (W : V ≃ₗ[K] V) (B (.inr (j, u))) = B (.inr (j, u)) := by
    change B.equiv B (swapIndex s c) (B (.inr (j, u))) = _
    rw [B.equiv_apply, swap_plane]
  have hKval : (kNat : V ≃ₗ[K] V) = k0 := by
    have he := hEvenWord [.inl (first, false), .inl (first, true)] b
      (by norm_num) (by simpa using hB)
    simpa [kNat, k0, P, M] using he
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
  have hGval : (gNat : V ≃ₗ[K] V) = g0 := by
    change (h : V ≃ₗ[K] V) * (W : V ≃ₗ[K] V) = g0
    rw [hHval]
  have hk2GL : k0 ^ 2 = 1 := by
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · cases u <;> by_cases hi : i = first <;>
        simp [k0, pow_two, LinearEquiv.mul_apply, hPapply, hMapply, hi]
    · cases u <;> simp [k0, pow_two, LinearEquiv.mul_apply, hPapply, hMapply]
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
  have hk2 : kNat ^ 2 = 1 := by
    apply Subtype.ext
    change (kNat : V ≃ₗ[K] V) ^ 2 = 1
    rw [hKval]
    exact hk2GL
  have hkg : Commute kNat gNat := by
    apply Subtype.ext
    change (kNat : V ≃ₗ[K] V) * (gNat : V ≃ₗ[K] V) =
      (gNat : V ≃ₗ[K] V) * (kNat : V ≃ₗ[K] V)
    rw [hKval, hGval]
    exact hkgGL
  have hg2 : gNat ^ 2 = kNat ^ c := by
    rw [pow_eq_pow_mod c hk2]
    apply Subtype.ext
    change (gNat : V ≃ₗ[K] V) ^ 2 = (kNat : V ≃ₗ[K] V) ^ (c % 2)
    rw [hGval, hKval]
    exact hg2GL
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
  have hGapply : ∀ i, (gNat : V ≃ₗ[K] V) (B i) =
      ((-1 : K) ^ hSign (swapIndex s c i)) • B (swapIndex s c i) := by
    intro i
    change (h : V ≃ₗ[K] V) ((W : V ≃ₗ[K] V) (B i)) = _
    change (h : V ≃ₗ[K] V) (B.equiv B (swapIndex s c) (B i)) = _
    rw [B.equiv_apply]
    exact hHapply _
  have hFqg : FqNat gNat = gNat :=
    fixed_signed_basis B SO σ σV hσB FqNat hFqNat gNat (swapIndex s c)
      (fun i => hSign (swapIndex s c i)) hGapply
  let kSign (i : Index s c) : ℕ :=
    match i with
    | .inl (j, _) => if j = first then 1 else 0
    | .inr _ => 0
  have hKapply : ∀ i, (kNat : V ≃ₗ[K] V) (B i) = ((-1 : K) ^ kSign i) • B i := by
    intro i
    rw [hKval]
    rcases i with ⟨i, u⟩ | ⟨j, u⟩
    · cases u <;> by_cases hi : i = first <;>
        simp [kSign, k0, LinearEquiv.mul_apply, hPapply, hMapply, hi]
    · cases u <;> simp [kSign, k0, LinearEquiv.mul_apply, hPapply, hMapply]
  have hFqk : FqNat kNat = kNat :=
    fixed_signed_basis B SO σ σV hσB FqNat hFqNat kNat id kSign hKapply
  have hF0k : F0Nat kNat = kNat := by
    change (MulAut.conj kNat ^ (s ^ 2 * r)) (FqNat kNat) = kNat
    rw [hFqk]
    exact conj_pow_fixed kNat kNat (Commute.refl _) _
  have hF0g : F0Nat gNat = gNat := by
    change (MulAut.conj kNat ^ (s ^ 2 * r)) (FqNat gNat) = gNat
    rw [hFqg]
    exact conj_pow_fixed kNat gNat hkg _
  have hFk : FNat kNat = kNat := by
    change (MulAut.conj kNat ^ x) (F0Nat kNat) = kNat
    rw [hF0k]
    exact conj_pow_fixed kNat kNat (Commute.refl _) _
  have hFg : FNat gNat = gNat := by
    change (MulAut.conj kNat ^ x) (F0Nat gNat) = gNat
    rw [hF0g]
    exact conj_pow_fixed kNat gNat hkg _
  have hkS : Commute kNat tNat := by
    apply Subtype.ext
    apply B.ext'
    rintro (⟨i, u⟩ | ⟨j, u⟩)
    · cases u <;> by_cases hi : i = first <;>
        simp [LinearEquiv.mul_apply, hKapply, kSign, hSPlus, hSMinus, hi]
    · cases u <;> simp [LinearEquiv.mul_apply, hKapply, kSign, hSE, hSJ]
  have hParameter : pi tNat = sDual := rfl
  have hkcentral : Commute (pi kNat) sDual := by
    have he := congrArg pi hkS.eq
    apply (commute_iff_eq _ _).2
    simpa only [map_mul, hParameter] using he
  have hAntiS : ∀ v : V, (gNat : V ≃ₗ[K] V) ((tNat : V ≃ₗ[K] V) v) =
      -((tNat : V ≃ₗ[K] V) ((gNat : V ≃ₗ[K] V) v)) := by
    have he : (gNat : V ≃ₗ[K] V).toLinearMap.comp (tNat : V ≃ₗ[K] V).toLinearMap =
        -((tNat : V ≃ₗ[K] V).toLinearMap.comp (gNat : V ≃ₗ[K] V).toLinearMap) := by
      apply B.ext
      rintro (⟨i, u⟩ | ⟨j, u⟩)
      · cases u <;> rcases Nat.mod_two_eq_zero_or_one c with he | he <;>
          by_cases hi : i = first <;>
          simp [LinearMap.comp_apply, hGapply, swap_block, hSign, planeSign,
            hSPlus, hSMinus, he, hi]
      · cases u <;> rcases Nat.mod_two_eq_zero_or_one c with he | he <;>
          simp [LinearMap.comp_apply, hGapply, swap_plane, hSign, planeSign,
            hSE, hSJ, he]
    intro v
    exact congrArg (fun l : V →ₗ[K] V => l v) he
  let minusSO : SO := gNat * tNat * gNat⁻¹ * tNat⁻¹
  have hMinusSO : ∀ v : V, (minusSO : V ≃ₗ[K] V) v = -v := by
    intro v
    change (gNat : V ≃ₗ[K] V) ((tNat : V ≃ₗ[K] V)
      ((gNat⁻¹ : V ≃ₗ[K] V) ((tNat⁻¹ : V ≃ₗ[K] V) v))) = -v
    rw [hAntiS]
    simp
  have hcentral : Commute (pi gNat) sDual := by
    have he := hPiMinus minusSO hMinusSO
    change pi (gNat * tNat * gNat⁻¹ * tNat⁻¹) = 1 at he
    simp only [map_mul, map_inv, hParameter] at he
    have hcj : pi gNat * sDual * (pi gNat)⁻¹ = sDual := mul_inv_eq_one.mp he
    exact (mul_inv_eq_iff_eq_mul).mp hcj
  have hFDk : Fdual (pi kNat) = pi kNat :=
    (hFDual kNat).symm.trans (congrArg pi hFk)
  have hFDg : Fdual (pi gNat) = pi gNat :=
    (hFDual gNat).symm.trans (congrArg pi hFg)
  exact ⟨gSpin, hgSpin, hgMinus, hgPlanes, hgS, hprojection.1, hprojection.2,
    hk2, hkg, hg2, hFk, hFg, hkcentral, hcentral, hFDk, hFDg⟩

end Feit.OddDOriginalY0RationalComponentRepresentativesR69
