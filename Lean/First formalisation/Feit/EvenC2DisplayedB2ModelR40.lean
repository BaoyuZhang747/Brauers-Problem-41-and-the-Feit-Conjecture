import Feit.EvenC2PrincipalPhaseR40
import Feit.B2RationalSplitModelInputR30
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! The literal four scalar characters and displayed two-dimensional B2 model.
The algebra map and an explicit right inverse are constructed. The SAME presented Hecke
dimension-eight specialization of the retained TypeBBasisInput is used only
for injectivity. Its separate identification with the actual rational-flag
commutant preserves both unnormalised generators. Neither a split equivalence nor block faithfulness is
an input. No general Coxeter word reduction is rebuilt here. -/
noncomputable section
namespace Feit.EvenC2DisplayedB2ModelR40
open B2RationalSplitModelInputR30
open EvenC2PrincipalPhaseR40 (simpleS simpleT)

/-- The literal first generator in all five factors. -/
def modelS (q : ℚ) : Model
  | .inl (a, _) => !![scalarValue q a]
  | .inr _ => simpleS q

/-- The literal second generator in all five factors. -/
def modelT (q : ℚ) : Model
  | .inl (_, b) => !![scalarValue q b]
  | .inr _ => simpleT q

def modelGenerator (q : ℚ) (i : Fin 2) : Model :=
  if i = 0 then modelS q else modelT q

private theorem model_quadratic (q : ℚ) (hq : 0 < q) (i : Fin 2) :
    (modelGenerator q i - algebraMap ℚ Model q) * (modelGenerator q i + 1) = 0 := by
  have hq1 : q+1 ≠ 0 := by linarith
  have hscalar (a : Bool) :
      ((!![scalarValue q a] : Matrix (Fin 1) (Fin 1) ℚ) - algebraMap ℚ _ q) *
        (!![scalarValue q a] + 1) = 0 := by
    cases a <;> ext u v <;> fin_cases u <;> fin_cases v <;>
      norm_num [scalarValue, Matrix.mul_apply, Fin.sum_univ_one,
        Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;> ring
  have hs : (simpleS q - algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) *
      (simpleS q + 1) = 0 := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [simpleS, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;> ring
  have ht : (simpleT q - algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) *
      (simpleT q + 1) = 0 := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [simpleT, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;> field_simp [hq1] <;> ring
  fin_cases i <;> funext l
  all_goals
    cases l with
    | inl ab =>
      rcases ab with ⟨a,b⟩
      first | exact hscalar a | exact hscalar b
    | inr u =>
      cases u
      first | exact hs | exact ht

private theorem model_braid (q : ℚ) (hq : 0 < q) (i j : Fin 2) :
    CoxeterHeckePresentationR2.word (modelGenerator q)
      (CoxeterSystem.braidWord (CoxeterMatrix.B 2) i j) =
    CoxeterHeckePresentationR2.word (modelGenerator q)
      (CoxeterSystem.braidWord (CoxeterMatrix.B 2) j i) := by
  have hq1 : q+1 ≠ 0 := by linarith
  have hscalar (a b : Bool) :
      ( !![scalarValue q a] : Matrix (Fin 1) (Fin 1) ℚ) *
        (!![scalarValue q b] * (!![scalarValue q a] * !![scalarValue q b])) =
      !![scalarValue q b] * (!![scalarValue q a] * (!![scalarValue q b] * !![scalarValue q a])) := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_one] <;> ring
  have hmatrix : simpleS q * (simpleT q * (simpleS q * simpleT q)) =
      simpleT q * (simpleS q * (simpleT q * simpleS q)) := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [simpleS, simpleT, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hq1] <;> ring
  fin_cases i <;> fin_cases j <;>
    simp [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord, CoxeterMatrix.B,
      CoxeterHeckePresentationR2.word, modelGenerator]
  all_goals
    funext l
    cases l with
    | inl ab =>
      rcases ab with ⟨a,b⟩
      first | exact hscalar a b | exact (hscalar a b).symm
    | inr u =>
      cases u
      first | exact hmatrix | exact hmatrix.symm

/-- The actual quotient evaluator, with all quadratic and braid relations proved. -/
def evaluation (q : ℚ) (hq : 0 < q) : Hecke q →ₐ[ℚ] Model :=
  CoxeterHeckePresentationR2.evaluate ℚ (CoxeterMatrix.B 2) (fun _ => q)
    (modelGenerator q) (model_quadratic q hq) (model_braid q hq)

theorem evaluation_generator (q : ℚ) (hq : 0 < q) (i : Fin 2) :
    evaluation q hq (CoxeterHeckePresentationR2.generator ℚ
      (CoxeterMatrix.B 2) (fun _ => q) i) = modelGenerator q i :=
  CoxeterHeckePresentationR2.evaluate_generator ℚ (CoxeterMatrix.B 2) (fun _ => q)
    (modelGenerator q) (model_quadratic q hq) (model_braid q hq) i

/-- A quadratic-root projector as an actual polynomial, not a supplied idempotent. -/
def rootProjector {A : Type*} [Ring A] [Algebra ℚ A] (q : ℚ) (a : Bool) (x : A) : A :=
  if a then (q+1)⁻¹ • (x+1) else (q+1)⁻¹ • (algebraMap ℚ A q-x)

/-- This polynomial kills four scalar factors and is one on the displayed Mat2. -/
def blockProjector {A : Type*} [Ring A] [Algebra ℚ A] (q : ℚ) (s t : A) : A :=
  let z := (s+t-algebraMap ℚ A (q-1))^2
  (2*q*(2*q-(q+1)^2))⁻¹ • (z*(z-algebraMap ℚ A ((q+1)^2)))

/-- Eight explicit preimages, combined with the eight entries of the target. -/
def preimage (q : ℚ) (x : Model) : Hecke q :=
  let s := CoxeterHeckePresentationR2.generator ℚ (CoxeterMatrix.B 2) (fun _ => q) 0
  let t := CoxeterHeckePresentationR2.generator ℚ (CoxeterMatrix.B 2) (fun _ => q) 1
  let e := blockProjector q s t
  let a := rootProjector q true s
  let b := rootProjector q false s
  let c := rootProjector q true t
  let d := rootProjector q false t
  let k : ℚ := 2*q*(q^2+1)/(q+1)^2
  (x (.inl (false,false)) (0 : Fin 1) (0 : Fin 1)) • ((1-e)*b*d) +
  (x (.inl (false,true)) (0 : Fin 1) (0 : Fin 1)) • ((1-e)*b*c) +
  (x (.inl (true,false)) (0 : Fin 1) (0 : Fin 1)) • ((1-e)*a*d) +
  (x (.inl (true,true)) (0 : Fin 1) (0 : Fin 1)) • ((1-e)*a*c) +
  (x (.inr ()) (0 : Fin 2) (0 : Fin 2)) • (e*a) +
  (x (.inr ()) (0 : Fin 2) (1 : Fin 2)) • (e*a*t*b) +
  (x (.inr ()) (1 : Fin 2) (0 : Fin 2) / k) • (e*b*t*a) +
  (x (.inr ()) (1 : Fin 2) (1 : Fin 2)) • (e*b)

theorem evaluation_preimage (q : ℚ) (hq : 0 < q) (x : Model) :
    evaluation q hq (preimage q x) = x := by
  change (∀ l : Label, Fin (size l) → Fin (size l) → ℚ) at x
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hq1 : q+1 ≠ 0 := by linarith
  have hsq : q^2+1 ≠ 0 := by nlinarith [sq_nonneg q]
  have hgap : 2*q-(q+1)^2 ≠ 0 := by nlinarith [sq_nonneg q]
  let s := CoxeterHeckePresentationR2.generator ℚ (CoxeterMatrix.B 2) (fun _ => q) 0
  let t := CoxeterHeckePresentationR2.generator ℚ (CoxeterMatrix.B 2) (fun _ => q) 1
  let e := blockProjector q s t
  let ps := rootProjector q true s
  let ms := rootProjector q false s
  let pt := rootProjector q true t
  let mt := rootProjector q false t
  let k : ℚ := 2*q*(q^2+1)/(q+1)^2
  have hpre : preimage q x =
      (x (.inl (false,false)) (0 : Fin 1) (0 : Fin 1)) • ((1-e)*ms*mt) +
      (x (.inl (false,true)) (0 : Fin 1) (0 : Fin 1)) • ((1-e)*ms*pt) +
      (x (.inl (true,false)) (0 : Fin 1) (0 : Fin 1)) • ((1-e)*ps*mt) +
      (x (.inl (true,true)) (0 : Fin 1) (0 : Fin 1)) • ((1-e)*ps*pt) +
      (x (.inr ()) (0 : Fin 2) (0 : Fin 2)) • (e*ps) +
      (x (.inr ()) (0 : Fin 2) (1 : Fin 2)) • (e*ps*t*ms) +
      (x (.inr ()) (1 : Fin 2) (0 : Fin 2) / k) • (e*ms*t*ps) +
      (x (.inr ()) (1 : Fin 2) (1 : Fin 2)) • (e*ms) := rfl
  have hblock {A : Type} [Ring A] [Algebra ℚ A] (E : Hecke q →ₐ[ℚ] A) :
      E (blockProjector q s t) = blockProjector q (E s) (E t) := by
    simp only [blockProjector, map_smul E, map_mul E, map_sub E, map_pow E,
      map_add E, E.commutes]
  funext l
  cases l with
  | inl ab =>
    rcases ab with ⟨a,b⟩
    let E : Hecke q →ₐ[ℚ] Matrix (Fin 1) (Fin 1) ℚ :=
      (Pi.evalAlgHom ℚ (fun l : Label => Matrix (Fin (size l)) (Fin (size l)) ℚ)
        (.inl (a,b))).comp (evaluation q hq)
    change E (preimage q x) = x (.inl (a,b))
    have hs : E s = !![scalarValue q a] := by
      change evaluation q hq s (.inl (a,b)) = _
      rw [evaluation_generator] <;> rfl
    have ht : E t = !![scalarValue q b] := by
      change evaluation q hq t (.inl (a,b)) = _
      rw [evaluation_generator] <;> rfl
    have he : E e = 0 := by
      change E (blockProjector q s t) = 0
      rw [hblock E, hs, ht]
      have hn :
          ((!![scalarValue q a] + !![scalarValue q b] -
              algebraMap ℚ (Matrix (Fin 1) (Fin 1) ℚ) (q-1))^2) *
            ((!![scalarValue q a] + !![scalarValue q b] -
              algebraMap ℚ (Matrix (Fin 1) (Fin 1) ℚ) (q-1))^2 -
              algebraMap ℚ (Matrix (Fin 1) (Fin 1) ℚ) ((q+1)^2)) = 0 := by
        cases a <;> cases b <;> ext u v <;> fin_cases u <;> fin_cases v <;>
          norm_num [scalarValue, pow_two, Matrix.mul_apply, Fin.sum_univ_one,
            Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;> ring <;>
          simp only [or_true, true_or]
      unfold blockProjector
      dsimp only
      rw [hn, smul_zero]
    rw [hpre]
    simp only [map_add E, map_smul E, map_mul E, map_sub E, map_one E, he,
      sub_zero, zero_mul, smul_zero, add_zero, one_mul]
    simp only [ps, ms, pt, mt, rootProjector, Bool.false_eq_true, if_true, if_false, map_smul E,
      map_add E, map_sub E, map_one E, E.commutes, hs, ht]
    cases a <;> cases b <;> ext u v <;> fin_cases u <;> fin_cases v <;>
      norm_num [scalarValue, Matrix.mul_apply, Fin.sum_univ_one,
        Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;>
      field_simp [hq1] <;> ring
  | inr u =>
    cases u
    let E : Hecke q →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
      (Pi.evalAlgHom ℚ (fun l : Label => Matrix (Fin (size l)) (Fin (size l)) ℚ)
        (.inr ())).comp (evaluation q hq)
    change E (preimage q x) = x (.inr ())
    have hs : E s = simpleS q := by
      change evaluation q hq s (.inr ()) = _
      rw [evaluation_generator] <;> rfl
    have ht : E t = simpleT q := by
      change evaluation q hq t (.inr ()) = _
      rw [evaluation_generator] <;> rfl
    have he : E e = 1 := by
      change E (blockProjector q s t) = 1
      rw [hblock E, hs, ht]
      unfold blockProjector
      rw [EvenC2PrincipalPhaseR40.model_J_square q hq1]
      have hn :
          algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (2*q) *
              (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (2*q) -
                algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) ((q+1)^2)) =
            algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (2*q*(2*q-(q+1)^2)) := by
        rw [← map_sub, ← map_mul]
      dsimp only
      rw [hn, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hq0) hgap), one_smul]
    rw [hpre]
    simp only [map_add E, map_smul E, map_mul E, map_sub E, map_one E, he,
      sub_self, zero_mul, smul_zero, zero_add, one_mul]
    simp only [ps, ms, rootProjector, Bool.false_eq_true, if_true, if_false, map_smul E,
      map_add E, map_sub E, map_one E, E.commutes, hs, ht]
    ext u v
    fin_cases u <;> fin_cases v <;>
      norm_num [k, simpleS, simpleT, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;>
      field_simp [hq0,hq1,hsq] <;> ring

theorem evaluation_surjective (q : ℚ) (hq : 0 < q) :
    Function.Surjective (evaluation q hq) :=
  fun x => ⟨preimage q x, evaluation_preimage q hq x⟩

theorem model_finrank : Module.finrank ℚ Model = 8 := by
  classical
  change Module.finrank ℚ (∀ i : Label, Matrix (Fin (size i)) (Fin (size i)) ℚ) = 8
  rw [Module.finrank_pi_fintype]
  norm_num [Label, size, Module.finrank_matrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-- Only the precise same-Hecke dimension input is needed for injectivity. -/
def splitEquiv (q : ℚ) (hq : 0 < q) [FiniteDimensional ℚ (Hecke q)]
    (hdim : Module.finrank ℚ (Hecke q) = 8) : Hecke q ≃ₐ[ℚ] Model :=
  AlgEquiv.ofBijective (evaluation q hq)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (evaluation q hq).toLinearMap) (hdim.trans model_finrank.symm)).mpr (evaluation_surjective q hq),
      evaluation_surjective q hq⟩

/-- The retained B2 label machinery receives the actual displayed split map. -/
theorem split_input (q : ℚ) (hq : 0 < q) [FiniteDimensional ℚ (Hecke q)]
    (hdim : Module.finrank ℚ (Hecke q) = 8) : Input q := by
  refine ⟨splitEquiv q hq hdim, ?_⟩
  intro a b
  change (evaluation q hq _ (.inl (a,b))) (0 : Fin 1) (0 : Fin 1) = scalarValue q a ∧
    (evaluation q hq _ (.inl (a,b))) (0 : Fin 1) (0 : Fin 1) = scalarValue q b
  simp [evaluation_generator, modelGenerator, modelS, modelT]

end Feit.EvenC2DisplayedB2ModelR40
