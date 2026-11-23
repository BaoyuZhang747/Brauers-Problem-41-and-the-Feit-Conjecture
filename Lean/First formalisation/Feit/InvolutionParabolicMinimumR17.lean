import Feit.InvolutionReducedWordsR17

/-! Minimal representatives and additive parabolic prefixes, from a reduced
sublist property. The actual relative reflection instance discharges that
property by the proved sign-deletion argument. -/
noncomputable section
open scoped Classical
namespace Feit.InvolutionParabolicMinimumR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17

variable {B W : Type*} [Group W] (s : B → W) (hsq : ∀ i, s i * s i = 1)

def parabolic (U : Set B) : Subgroup (generated s) :=
  Subgroup.closure {w | ∃ i ∈ U, wordElement s [i] = w}

theorem word_mem_parabolic (U : Set B) (a : List B) (ha : ∀ i ∈ a, i ∈ U) :
    wordElement s a ∈ parabolic s U := by
  revert ha
  induction a with
  | nil =>
    intro ha
    exact (parabolic s U).one_mem
  | cons i a ih =>
    intro ha
    have he : wordElement s (i :: a) = wordElement s [i] * wordElement s a :=
      wordElement_append s [i] a
    rw [he]
    exact (parabolic s U).mul_mem (Subgroup.subset_closure ⟨i, ha i (by simp), rfl⟩)
      (ih (fun j hj => ha j (by simp [hj])))

include hsq in
theorem exists_parabolic_word (U : Set B) (v : generated s) (hv : v ∈ parabolic s U) :
    ∃ a : List B, (∀ i ∈ a, i ∈ U) ∧ wordElement s a = v := by
  refine Subgroup.closure_induction
    (p := fun v _ => ∃ a : List B, (∀ i ∈ a, i ∈ U) ∧ wordElement s a = v)
    ?_ ?_ ?_ ?_ hv
  · rintro v ⟨i, hi, rfl⟩
    exact ⟨[i], by simpa using hi, rfl⟩
  · exact ⟨[], by simp, rfl⟩
  · intro x y hx hy hax hay
    obtain ⟨a, ha, rfl⟩ := hax
    obtain ⟨b, hb, rfl⟩ := hay
    refine ⟨a ++ b, ?_, wordElement_append s a b⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (ha i) (hb i)
  · intro x hx hax
    obtain ⟨a, ha, rfl⟩ := hax
    exact ⟨a.reverse, fun i hi => ha i (List.mem_reverse.mp hi),
      wordElement_reverse s hsq a⟩

variable (hsub : ∀ a : List B, ∃ b : List B, b.Sublist a ∧
  wordElement s b = wordElement s a ∧ IsReduced s hsq b)

include hsub

theorem exists_reduced_parabolic_word (U : Set B) (v : generated s)
    (hv : v ∈ parabolic s U) :
    ∃ a : List B, (∀ i ∈ a, i ∈ U) ∧ wordElement s a = v ∧ IsReduced s hsq a := by
  obtain ⟨a, ha, he⟩ := exists_parabolic_word s hsq U v hv
  obtain ⟨b, hb, hbe, hred⟩ := hsub a
  exact ⟨b, fun i hi => ha i (hb.subset hi), hbe.trans he, hred⟩

theorem length_mul_of_minimal (U : Set B) (x : generated s)
    (hmin : ∀ u ∈ parabolic s U, length s hsq x ≤ length s hsq (u * x))
    (v : generated s) (hv : v ∈ parabolic s U) :
    length s hsq (v * x) = length s hsq v + length s hsq x := by
  obtain ⟨a, ha, hea, hreda⟩ := exists_reduced_parabolic_word s hsq hsub U v hv
  obtain ⟨b, heb, hlb⟩ := exists_reduced s hsq x
  obtain ⟨c, hc, hec, hredc⟩ := hsub (a ++ b)
  obtain ⟨a', b', rfl, haa, hbb⟩ := List.sublist_append_iff.mp hc
  have he : wordElement s a' * wordElement s b' = v * x := by
    simpa only [wordElement_append, hea, heb] using hec
  have hpa : wordElement s a' ∈ parabolic s U :=
    word_mem_parabolic s U a' (fun i hi => ha i (haa.subset hi))
  have hbprod : wordElement s b' = ((wordElement s a')⁻¹ * v) * x := by
    calc
      wordElement s b' = (wordElement s a')⁻¹ *
          (wordElement s a' * wordElement s b') := by simp
      _ = _ := by rw [he, mul_assoc]
  have hminb := hmin ((wordElement s a')⁻¹ * v)
    ((parabolic s U).mul_mem ((parabolic s U).inv_mem hpa) hv)
  rw [← hbprod] at hminb
  have hbnd := length_word_le s hsq b'
  have hble := hbb.length_le
  have hbeq : b' = b := hbb.eq_of_length (by omega)
  subst b'
  rw [heb] at he
  have haeq : wordElement s a' = v := mul_right_cancel he
  have habnd := length_word_le s hsq a'
  rw [haeq] at habnd
  have hale := haa.length_le
  change length s hsq (wordElement s a) = a.length at hreda
  rw [hea] at hreda
  change length s hsq (wordElement s (a' ++ b)) = (a' ++ b).length at hredc
  rw [wordElement_append, haeq, heb, List.length_append] at hredc
  omega

theorem exists_minimal_decomposition (U : Set B) (w : generated s) :
    ∃ v x : generated s, v ∈ parabolic s U ∧ w = v * x ∧
      (∀ u ∈ parabolic s U, length s hsq x ≤ length s hsq (u * x)) ∧
      (∀ u ∈ parabolic s U,
        length s hsq (u * x) = length s hsq u + length s hsq x) := by
  have hex : ∃ n : ℕ, ∃ u : parabolic s U, length s hsq ((u : generated s) * w) = n :=
    ⟨length s hsq w, 1, by simp⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  let x : generated s := (u : generated s) * w
  have hmin : ∀ v ∈ parabolic s U, length s hsq x ≤ length s hsq (v * x) := by
    intro v hv
    have hn := Nat.find_min' hex
      (show ∃ z : parabolic s U, length s hsq ((z : generated s) * w) =
        length s hsq (v * x) from ⟨⟨v, hv⟩ * u, by simp [x, mul_assoc]⟩)
    change length s hsq ((u : generated s) * w) ≤ _
    exact hu.trans_le hn
  exact ⟨(u : generated s)⁻¹, x, (parabolic s U).inv_mem u.property,
    by simp [x], hmin, fun v hv => length_mul_of_minimal s hsq hsub U x hmin v hv⟩

end Feit.InvolutionParabolicMinimumR17
