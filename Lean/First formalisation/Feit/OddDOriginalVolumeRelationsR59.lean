import Feit.OddDOriginalRationalSwapR54
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Original even-volume relations for the A/C application.

The primitive dictionary is interpreted at the actual Clifford units, the
faithful Spin inclusion, and the same normalized odd rational blocks. Odd
generators are Clifford units, not Spin elements. The even-word and generator
Frobenius identities refer to the prescribed ordered volumes and actual
coefficient Frobenius. In particular, the determinant signs must match the
quadratic/bilinear normalization of the original rational Gram matrix.

Only the aggregate commutator and Frobenius formulas are proved here. No signed
word uniqueness, finite centre, index, fixed-point count, projector or character
conclusion is an input. Source151 remains Case B only. Case C requires an
equivariant centre/torus quotient later; this module does not assume that its
full-space volume is Frobenius-fixed. The y=0 Case C and repeated-block bindings
remain separate original applicability obligations. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement

namespace Feit.OddDOriginalVolumeRelationsR59
open OddDOriginalRationalSwapR54

/-- Primitive multiplication and generator action at the designated original
Clifford/Spin objects. No aggregate word relation is supplied. -/
structure OriginalVolumeInput {H A : Type*} [Group H] [Group A] {s : ℕ}
    (zH : Subgroup.center H) (minusOne : Subgroup.center A)
    (volumeH : (Fin (2*s) → ZMod 2) → H)
    (cliff : H →* A) (generator : Fin (2*s) → A)
    (FH : H →* H) (FA : A →* A) (delta : Fin (2*s) → ZMod 2) : Prop where
  faithful : Function.Injective cliff
  scalar : cliff zH = minusOne
  anticommute : ∀ i j, i ≠ j →
    generator i * generator j = (minusOne : A) * (generator j * generator i)
  even_word : ∀ v, (∑ i, v i) = 0 →
    cliff (volumeH v) = (List.ofFn (fun i => generator i ^ (v i).val)).prod
  F_compat : ∀ h, FA (cliff h) = cliff (FH h)
  F_scalar : FA (minusOne : A) = minusOne
  F_generator : ∀ i, FA (generator i) =
    (minusOne : A) ^ (delta i).val * generator i

private def sign {A : Type*} [Group A] (z : Subgroup.center A) (a : ZMod 2) : A :=
  (z : A) ^ a.val

private theorem sign_zero {A : Type*} [Group A] (z : Subgroup.center A) :
    sign z 0 = 1 := by simp [sign]

private theorem sign_one {A : Type*} [Group A] (z : Subgroup.center A) :
    sign z 1 = z := by
  simp only [sign, show (1 : ZMod 2).val = 1 by decide, pow_one]

private theorem sign_add {A : Type*} [Group A] (z : Subgroup.center A)
    (hz : (z : A) * z = 1) (a b : ZMod 2) :
    sign z (a + b) = sign z a * sign z b := by
  have hbinary : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hbinary a with rfl | rfl <;> rcases hbinary b with rfl | rfl <;>
    simp only [sign, zero_add, add_zero,
      show (1 : ZMod 2) + 1 = 0 by decide,
      show (0 : ZMod 2).val = 0 by decide,
      show (1 : ZMod 2).val = 1 by decide,
      pow_zero, pow_one, one_mul, mul_one, hz]

private theorem sign_inv {A : Type*} [Group A] (z : Subgroup.center A)
    (hz : (z : A) * z = 1) (a : ZMod 2) : (sign z a)⁻¹ = sign z a := by
  apply inv_eq_of_mul_eq_one_left
  rw [← sign_add z hz, show a + a = 0 from
    (by decide : ∀ b : ZMod 2, b + b = 0) a, sign_zero]

private theorem sign_commute {A : Type*} [Group A] (z : Subgroup.center A)
    (a : ZMod 2) (x : A) : Commute (sign z a) x := by
  have hc : Commute (z : A) x := (Subgroup.mem_center_iff.mp z.property x).symm
  exact hc.pow_left a.val

private theorem signed_prod {A I : Type*} [Group A] (z : Subgroup.center A)
    (hz : (z : A) * z = 1) (l : List I) (c : I → ZMod 2) (g : I → A) :
    (l.map (fun i => sign z (c i) * g i)).prod =
      sign z (l.map c).sum * (l.map g).prod := by
  induction l with
  | nil => simp [sign_zero]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, sign_add z hz]
    calc
      (sign z (c i) * g i) * (sign z (l.map c).sum * (l.map g).prod) =
          sign z (c i) * (g i * sign z (l.map c).sum) * (l.map g).prod := by
            simp only [mul_assoc]
      _ = sign z (c i) * (sign z (l.map c).sum * g i) * (l.map g).prod := by
            rw [← (sign_commute z (l.map c).sum (g i)).eq]
      _ = (sign z (c i) * sign z (l.map c).sum) * (g i * (l.map g).prod) := by
            simp only [mul_assoc]

private def word {A : Type*} [Group A] {n : ℕ} (g : Fin n → A)
    (v : Fin n → ZMod 2) : A :=
  (List.ofFn (fun i => g i ^ (v i).val)).prod

private theorem map_word {A : Type*} [Group A] {n : ℕ}
    (z : Subgroup.center A) (hz : (z : A) * z = 1)
    (g : Fin n → A) (f : A →* A) (c v : Fin n → ZMod 2)
    (hf : ∀ i, f (g i) = sign z (c i) * g i) :
    f (word g v) = sign z (∑ i, c i * v i) * word g v := by
  have hp (i : Fin n) : f (g i ^ (v i).val) =
      sign z (c i * v i) * g i ^ (v i).val := by
    have hb : v i = 0 ∨ v i = 1 :=
      (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (v i)
    rcases hb with hb | hb
    · simp [hb, sign_zero]
    · simp only [hb, show (1 : ZMod 2).val = 1 by decide, pow_one, mul_one]
      exact hf i
  unfold word
  rw [map_list_prod, List.map_ofFn]
  change (List.ofFn (fun i => f (g i ^ (v i).val))).prod = _
  simp_rw [hp]
  have h := signed_prod z hz (List.finRange n) (fun i => c i * v i)
    (fun i => g i ^ (v i).val)
  simpa only [← List.ofFn_eq_map, Fin.sum_ofFn] using h

private theorem generator_conj_word {A : Type*} [Group A] {n : ℕ}
    (z : Subgroup.center A) (hz : (z : A) * z = 1)
    (g : Fin n → A)
    (hanti : ∀ i j, i ≠ j → g i * g j = (z : A) * (g j * g i))
    (v : Fin n → ZMod 2) (hv : (∑ i, v i) = 0) (i : Fin n) :
    MulAut.conj (g i) (word g v) = sign z (v i) * word g v := by
  have hc (j : Fin n) : MulAut.conj (g i) (g j) =
      sign z (if i = j then 0 else 1) * g j := by
    by_cases hij : i = j
    · subst j
      simp [MulAut.conj_apply, sign_zero]
    · rw [if_neg hij, sign_one, MulAut.conj_apply, hanti i j hij]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hs : (∑ j, (if i = j then (0 : ZMod 2) else 1) * v j) = v i := by
    have he (j : Fin n) : (if i = j then (0 : ZMod 2) else 1) * v j =
        v j + if j = i then v i else 0 := by
      by_cases hij : i = j
      · subst j
        simp [show v i + v i = 0 from (by decide : ∀ a : ZMod 2, a + a = 0) (v i)]
      · simp [hij, Ne.symm hij]
    simp_rw [he]
    simp [Finset.sum_add_distrib, hv]
  have h := map_word z hz g (MulAut.conj (g i)).toMonoidHom
    (fun j => if i = j then 0 else 1) v hc
  simpa only [MulEquiv.coe_toMonoidHom, hs] using h

private theorem word_commutator {A : Type*} [Group A] {n : ℕ}
    (z : Subgroup.center A) (hz : (z : A) * z = 1)
    (g : Fin n → A)
    (hanti : ∀ i j, i ≠ j → g i * g j = (z : A) * (g j * g i))
    (v w : Fin n → ZMod 2) (hv : (∑ i, v i) = 0) :
    ⁅word g v, word g w⁆ = sign z (∑ i, v i * w i) := by
  have hc (i : Fin n) : ⁅g i, word g v⁆ = sign z (v i) := by
    have h := generator_conj_word z hz g hanti v hv i
    rw [conj_eq_commutatorElement_mul] at h
    exact mul_right_cancel h
  have hd (i : Fin n) : MulAut.conj (word g v) (g i) = sign z (v i) * g i := by
    rw [conj_eq_commutatorElement_mul, ← commutatorElement_inv, hc, sign_inv z hz]
  have h := map_word z hz g (MulAut.conj (word g v)).toMonoidHom v w hd
  change MulAut.conj (word g v) (word g w) = _ at h
  rw [conj_eq_commutatorElement_mul] at h
  exact mul_right_cancel h

section Original
variable {H A : Type*} [Group H] [Group A] {s : ℕ}
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FH : H →* H) (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (h : OriginalVolumeInput zH minusOne volumeH cliff generator FH FA delta)
  (hzH : zH * zH = 1)

include h hzH in
private theorem scalar_square : (minusOne : A) * minusOne = 1 := by
  rw [← h.scalar, ← map_mul]
  have he : (zH : H) * zH = 1 := congrArg Subtype.val hzH
  rw [he, map_one]

include h in
/-- The actual scalar is fixed under the same Spin Frobenius. -/
theorem scalar_frobenius : FH (zH : H) = zH := by
  apply h.faithful
  rw [← h.F_compat, h.scalar, h.F_scalar]

include h hzH in
/-- The original generator action derives the full even-word Frobenius formula. -/
theorem volume_frobenius (v : Fin (2*s) → ZMod 2) (hv : (∑ i, v i) = 0) :
    FH (volumeH v) = (zH : H) ^ (dot delta v).val * volumeH v := by
  apply h.faithful
  rw [← h.F_compat, map_mul, map_pow, h.scalar, h.even_word v hv]
  exact map_word minusOne (scalar_square zH minusOne volumeH cliff generator FH FA delta h hzH)
    generator FA delta v h.F_generator

include h hzH in
/-- Primitive block anticommutation derives the original even-word commutator. -/
theorem volume_commutator (v w : Fin (2*s) → ZMod 2)
    (hv : (∑ i, v i) = 0) (hw : (∑ i, w i) = 0) :
    ⁅volumeH v, volumeH w⁆ = (zH : H) ^ (dot v w).val := by
  apply h.faithful
  rw [map_commutatorElement, h.even_word v hv, h.even_word w hw, map_pow, h.scalar]
  exact word_commutator minusOne
    (scalar_square zH minusOne volumeH cliff generator FH FA delta h hzH)
    generator h.anticommute v w hv

end Original
end Feit.OddDOriginalVolumeRelationsR59
