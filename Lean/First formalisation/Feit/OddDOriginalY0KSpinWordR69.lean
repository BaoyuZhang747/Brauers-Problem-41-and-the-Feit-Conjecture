import Feit.OddDOriginalY0RationalComponentRepresentativesR69

/-! The original y=0, tau=0 two-letter Spin word, on the SAME dual
orthonormal basis and Clifford realization as the rational representative
producer. The two factor-conjugation equations are derived from the uniform
even-word/natural-action laws. No selected factor action is an input. This
endpoint includes c=0 and makes no rational Spin lifting or packet claim. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Module
namespace Feit.OddDOriginalY0KSpinWordR69
open OddDOriginalY0DualComponentWordsR69

local macro "cachedCliffConj" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0DualComponentWordsR69
    `Feit.OddDOriginalY0DualComponentWordsR69.cliffConj)).raw⟩
local macro "cachedScalarWord" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0DualComponentWordsR69
    `Feit.OddDOriginalY0DualComponentWordsR69.scalar_word)).raw⟩

theorem original_two_letter_spin_discrepancy
    {K V C H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H]
    (s c : ℕ) (first : Fin (2 * s ^ 2)) (B : Basis (Index s c) K V)
    (iota : V →ₗ[K] C) (cliff : H →* C) (hCliff : Function.Injective cliff)
    (SO : Subgroup (V ≃ₗ[K] V)) (natural : H →* SO)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (z : Subgroup.center H) (hScalar : cliff (z : H) = -1)
    (Tminus : H) (R : Fin c → H) (zeta : K)
    (hMinus : cliff Tminus = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (b : H)
    (hB : cliff b = iota (B (.inl (first, false))) * iota (B (.inl (first, true)))) :
    let S : H := Tminus * (List.ofFn R).prod
    b * Tminus * b⁻¹ = (z : H) * Tminus ∧
    (∀ j, b * R j * b⁻¹ = R j) ∧
    b * S * b⁻¹ = (z : H) * S := by
  classical
  dsimp only
  let P := reflection (.inl (first, false))
  let M := reflection (.inl (first, true))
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
  have hKval : (natural b).val = P * M := by
    have he := hEvenWord [.inl (first, false), .inl (first, true)] b
      (by norm_num) (by simpa using hB)
    simpa [P, M] using he
  have hKminus (i : Fin (2 * s ^ 2)) :
      (natural b).val (B (.inl (i, true))) =
        (if i = first then (-1 : K) else 1) • B (.inl (i, true)) := by
    rw [hKval]
    by_cases hi : i = first <;>
      simp [LinearEquiv.mul_apply, hPapply, hMapply, hi]
  have hKplane (j : Fin c) (u : Bool) :
      (natural b).val (B (.inr (j, u))) = B (.inr (j, u)) := by
    rw [hKval]
    simp [LinearEquiv.mul_apply, hPapply, hMapply]
  let Phi : C →ₐ[K] C := cachedCliffConj cliff b
  let v : Index s c → C := fun i => iota (B i)
  have hPhi (h : H) : Phi (cliff h) = cliff (b * h * b⁻¹) := by
    change cliff b * cliff h * cliff b⁻¹ = cliff (b * h * b⁻¹)
    rw [map_mul, map_mul]
  have hPhiBasis (i : Index s c) : Phi (v i) = iota ((natural b).val (B i)) := by
    change cliff b * iota (B i) * cliff b⁻¹ = _
    exact (hNatural b (B i)).symm
  have hPhiMinus (i : Fin (2 * s ^ 2)) :
      Phi (v (.inl (i, true))) =
        algebraMap K C (if i = first then (-1 : K) else 1) * v (.inl (i, true)) := by
    rw [hPhiBasis, hKminus, map_smul, Algebra.smul_def]
  have hPhiT : Phi (cliff Tminus) = (-1 : C) * cliff Tminus := by
    have he := cachedScalarWord
      (fun i : Fin (2 * s ^ 2) => if i = first then (-1 : K) else 1)
      (fun i => v (.inl (i, true))) (List.ofFn id)
    simp only [List.map_ofFn, Function.comp_def, id_eq] at he
    calc
      Phi (cliff Tminus) =
          (List.ofFn (fun i => Phi (v (.inl (i, true))))).prod := by
        rw [hMinus, map_list_prod, List.map_ofFn]
        rfl
      _ = (List.ofFn (fun i =>
          algebraMap K C (if i = first then (-1 : K) else 1) *
            v (.inl (i, true)))).prod := by simp only [hPhiMinus]
      _ = algebraMap K C
          (List.ofFn (fun i : Fin (2 * s ^ 2) => if i = first then (-1 : K) else 1)).prod *
          (List.ofFn (fun i => v (.inl (i, true)))).prod := he
      _ = (-1 : C) * cliff Tminus := by
        simp only [List.prod_ofFn, Fintype.prod_ite_eq', map_neg, map_one]
        rw [hMinus]
  have hPhiR (j : Fin c) : Phi (cliff (R j)) = cliff (R j) := by
    rw [hR]
    change Phi (algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + v (.inr (j, false)) * v (.inr (j, true)))) = _
    rw [map_mul, Phi.commutes, map_add, map_one, map_mul,
      hPhiBasis, hPhiBasis, hKplane, hKplane]
  have hkT : b * Tminus * b⁻¹ = (z : H) * Tminus := by
    apply hCliff
    rw [← hPhi, hPhiT, map_mul, hScalar]
  have hkR (j : Fin c) : b * R j * b⁻¹ = R j :=
    hCliff ((hPhi (R j)).symm.trans (hPhiR j))
  have hkProd : b * (List.ofFn R).prod * b⁻¹ = (List.ofFn R).prod := by
    change (MulAut.conj b) (List.ofFn R).prod = (List.ofFn R).prod
    rw [map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, MulAut.conj_apply, hkR]
  refine ⟨hkT, hkR, ?_⟩
  change (MulAut.conj b) (Tminus * (List.ofFn R).prod) =
    (z : H) * (Tminus * (List.ofFn R).prod)
  rw [map_mul]
  change (b * Tminus * b⁻¹) * (b * (List.ofFn R).prod * b⁻¹) = _
  rw [hkT, hkProd, mul_assoc]

end Feit.OddDOriginalY0KSpinWordR69
