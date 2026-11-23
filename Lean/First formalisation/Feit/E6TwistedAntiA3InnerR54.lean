import Feit.TypeA3FullTwistNormalizationR52

/-! ANTI9 on the literal four-letter Hecke algebra. The finite braid
calculation derives opposition for the saved word [0,1,0,2,1,0]. The same
unit is mapped into the actual full component and normalized by the retained
R52 scalar theorem. Full inner action follows from generator comparison;
it is not a new published assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedAntiA3InnerR54
open CoxeterHeckePresentationR2 TypeA3FullTwistProductR52
open E6FullTwistNormalizationR43

section Words
variable {R : Type*} [CommRing R]

private theorem word_append (q : R) (a b : List (Fin 3)) :
    word (simple q) (a ++ b) = word (simple q) a * word (simple q) b := by
  simp only [word, List.map_append, List.prod_append]

private theorem in_context (q : R) (pre post : List (Fin 3))
    {u v : List (Fin 3)} (h : word (simple q) u = word (simple q) v) :
    word (simple q) (pre ++ u ++ post) = word (simple q) (pre ++ v ++ post) := by
  simp only [word_append, h]

private theorem swap_step (q : R) (i j : Fin 3)
    (h : CoxeterMatrix.A 3 i j = 2) (pre post : List (Fin 3)) :
    word (simple q) (pre ++ [i,j] ++ post) =
      word (simple q) (pre ++ [j,i] ++ post) := by
  apply in_context q pre post
  simpa only [word_cons, word_nil, mul_one, simple] using
    braid_two R (CoxeterMatrix.A 3) (fun _ => q) i j h

private theorem braid_step (q : R) (i j : Fin 3)
    (h : CoxeterMatrix.A 3 i j = 3) (pre post : List (Fin 3)) :
    word (simple q) (pre ++ [i,j,i] ++ post) =
      word (simple q) (pre ++ [j,i,j] ++ post) := by
  apply in_context q pre post
  simpa only [word_cons, word_nil, mul_one, simple, mul_assoc] using
    braid_three R (CoxeterMatrix.A 3) (fun _ => q) i j h

private theorem opposition_0 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 0] = word (simple q) [2, 0, 1, 0, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 0] = word (simple q) [0, 1, 2, 0, 1, 0, 0] :=
      swap_step q 0 2 (by decide) [0, 1] [1, 0, 0]
    _ = word (simple q) [0, 1, 2, 1, 0, 1, 0] :=
      braid_step q 0 1 (by decide) [0, 1, 2] [0]
    _ = word (simple q) [0, 2, 1, 2, 0, 1, 0] :=
      braid_step q 1 2 (by decide) [0] [0, 1, 0]
    _ = word (simple q) [2, 0, 1, 2, 0, 1, 0] :=
      swap_step q 0 2 (by decide) [] [1, 2, 0, 1, 0]
    _ = word (simple q) [2, 0, 1, 0, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [2, 0, 1] [1, 0]

private theorem opposition_1 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 1] = word (simple q) [1, 0, 1, 0, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 1] = word (simple q) [1, 0, 1, 2, 1, 0, 1] :=
      braid_step q 0 1 (by decide) [] [2, 1, 0, 1]
    _ = word (simple q) [1, 0, 1, 2, 0, 1, 0] :=
      braid_step q 1 0 (by decide) [1, 0, 1, 2] []
    _ = word (simple q) [1, 0, 1, 0, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [1, 0, 1] [1, 0]

private theorem opposition_2 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 2] = word (simple q) [0, 0, 1, 0, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 2] = word (simple q) [0, 1, 0, 2, 1, 2, 0] :=
      swap_step q 0 2 (by decide) [0, 1, 0, 2, 1] []
    _ = word (simple q) [0, 1, 0, 1, 2, 1, 0] :=
      braid_step q 2 1 (by decide) [0, 1, 0] [0]
    _ = word (simple q) [0, 0, 1, 0, 2, 1, 0] :=
      braid_step q 1 0 (by decide) [0] [2, 1, 0]

theorem delta_mul_simple (q : R) (i : Fin 3) :
    delta q * simple q i = simple q i.rev * delta q := by
  fin_cases i
  · change delta q * simple q 0 = simple q 2 * delta q
    simpa only [delta, longestWord, word_cons, word_nil, mul_one, mul_assoc] using opposition_0 q
  · change delta q * simple q 1 = simple q 1 * delta q
    simpa only [delta, longestWord, word_cons, word_nil, mul_one, mul_assoc] using opposition_1 q
  · change delta q * simple q 2 = simple q 0 * delta q
    simpa only [delta, longestWord, word_cons, word_nil, mul_one, mul_assoc] using opposition_2 q
end Words

section Units
variable {R : Type*} [Field R]
private theorem quadratic_left (q : R) (i : Fin 3) :
    (simple q i - (algebraMap R (TypeA R 4 q) q - 1)) * simple q i =
      algebraMap R (TypeA R 4 q) q := by
  have hs : simple q i * simple q i =
      (algebraMap R (TypeA R 4 q) q - 1) * simple q i +
        algebraMap R (TypeA R 4 q) q :=
    generator_sq R (CoxeterMatrix.A 3) (fun _ => q) i
  rw [sub_mul, hs, add_sub_cancel_left]

private theorem quadratic_right (q : R) (i : Fin 3) :
    simple q i * (simple q i - (algebraMap R (TypeA R 4 q) q - 1)) =
      algebraMap R (TypeA R 4 q) q := by
  have hc : simple q i * (simple q i - (algebraMap R (TypeA R 4 q) q - 1)) =
      (simple q i - (algebraMap R (TypeA R 4 q) q - 1)) * simple q i := by
    simpa only [map_sub, map_one] using
      _root_.Algebra.mul_sub_algebraMap_commutes (simple q i) (q - 1)
  rw [hc, quadratic_left]

def simpleUnit (q : R) (hq : q ≠ 0) (i : Fin 3) : (TypeA R 4 q)ˣ where
  val := simple q i
  inv := algebraMap R (TypeA R 4 q) q⁻¹ *
    (simple q i - (algebraMap R (TypeA R 4 q) q - 1))
  val_inv := by
    rw [← mul_assoc, ← _root_.Algebra.commutes q⁻¹ (simple q i), mul_assoc,
      quadratic_right, ← map_mul, inv_mul_cancel₀ hq, map_one]
  inv_val := by
    rw [mul_assoc, quadratic_left, ← map_mul, inv_mul_cancel₀ hq, map_one]

theorem simpleUnit_val (q : R) (hq : q ≠ 0) (i : Fin 3) :
    (simpleUnit q hq i).val = simple q i := rfl

def deltaUnit (q : R) (hq : q ≠ 0) : (TypeA R 4 q)ˣ :=
  word (simpleUnit q hq) longestWord

theorem deltaUnit_val (q : R) (hq : q ≠ 0) :
    (deltaUnit q hq).val = delta q := by
  simp only [deltaUnit, delta, longestWord, word_cons, word_nil,
    Units.val_mul, Units.val_one, simpleUnit_val]


theorem deltaUnit_conjugates_simple (q : R) (hq : q ≠ 0) (i : Fin 3) :
    (deltaUnit q hq).val * simple q i * ((deltaUnit q hq)⁻¹).val =
      simple q i.rev := by
  rw [deltaUnit_val, delta_mul_simple, mul_assoc, ← deltaUnit_val q hq,
    Units.mul_inv, mul_one]
end Units

section Component
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- An actual quotient/component map preserves the concrete longest unit. -/
def componentLongestUnit (q : K) (hq : q ≠ 0)
    (H : TypeA K 4 q →ₐ[K] A) : Aˣ :=
  Units.map H.toMonoidHom (deltaUnit q hq)

theorem componentLongestUnit_val (q : K) (hq : q ≠ 0)
    (H : TypeA K 4 q →ₐ[K] A) :
    (componentLongestUnit q hq H).val = H (delta q) := by
  change H (deltaUnit q hq).val = H (delta q)
  rw [deltaUnit_val]

/-- Generator covariance on the SAME full component determines the inner action. -/
theorem image_opposition (q : K) (H : TypeA K 4 q →ₐ[K] A) (f : A →ₐ[K] A)
    (hsimple : ∀ i : Fin 3, f (H (simple q i)) = H (simple q i.rev))
    (x : TypeA K 4 q) :
    H (delta q) * H x = f (H x) * H (delta q) := by
  refine generator_induction K (CoxeterMatrix.A 3) (fun _ => q)
    (P := fun x => H (delta q) * H x = f (H x) * H (delta q)) ?_ ?_ ?_ ?_ x
  · intro r
    rw [H.commutes, f.commutes]
    exact (Algebra.commutes r (H (delta q))).symm
  · intro i
    change H (delta q) * H (simple q i) = f (H (simple q i)) * H (delta q)
    rw [hsimple]
    exact (H.map_mul _ _).symm.trans ((congrArg H (delta_mul_simple q i)).trans (H.map_mul _ _))
  · intro a b ha hb
    simp only [map_add, mul_add, add_mul, ha, hb]
  · intro a b ha hb
    simp only [map_mul]
    calc
      H (delta q) * (H a * H b) = (H (delta q) * H a) * H b := (mul_assoc _ _ _).symm
      _ = (f (H a) * H (delta q)) * H b := by rw [ha]
      _ = f (H a) * (H (delta q) * H b) := mul_assoc _ _ _
      _ = f (H a) * (f (H b) * H (delta q)) := by rw [hb]
      _ = (f (H a) * f (H b)) * H (delta q) := (mul_assoc _ _ _).symm

theorem same_component_inner (q : K) (H : TypeA K 4 q →ₐ[K] A)
    (hH : Function.Surjective H) (f : A →ₐ[K] A)
    (hsimple : ∀ i : Fin 3, f (H (simple q i)) = H (simple q i.rev))
    (T : Aˣ) (hT : T.val = H (delta q)) (a : A) :
    T.val * a * T.inv = f a := by
  obtain ⟨x, rfl⟩ := hH a
  rw [hT, image_opposition q H f hsimple, mul_assoc, ← hT, T.val_inv, mul_one]

variable {V Tab : Type*} [AddCommGroup V] [Module K V]

/-- The already computed scalar normalization preserves this derived full inner action. -/
theorem same_normalized_component (mu : PartitionJordanStringsR3.PartitionOf 4)
    (q : K) (hq : q ≠ 0) (b : Module.Basis Tab K V)
    (labels : Tab → (Fin 4 ≃ TypeA3FullTwistScalarR52.Cells mu))
    (H : TypeA K 4 q →ₐ[K] A) (hH : Function.Surjective H)
    (sigma : A →ₐ[K] Module.End K V) (hsigma : Function.Injective sigma)
    (hseminormal : ∀ t k,
      (1 + (q - 1) • sigma (H (TypeA3FullTwistScalarR52.additive q k))) (b t) =
        q ^ TypeA3FullTwistScalarR52.cellContent mu (labels t k) • b t)
    (f : A →ₐ[K] A)
    (hsimple : ∀ i : Fin 3, f (H (simple q i)) = H (simple q i.rev)) :
    let B := normalizedUnit (componentLongestUnit q hq H)
      (TypeA3FullTwistNormalizationR52.normalizingScalar mu q)
      (TypeA3FullTwistNormalizationR52.normalizingScalar_ne_zero mu q hq)
    B ^ 2 = 1 ∧ ∀ a : A, B.val * a * B.inv = f a := by
  dsimp only
  obtain ⟨hsq, hconj⟩ := TypeA3FullTwistNormalizationR52.same_component_normalized_involution
    mu q hq b labels H sigma hsigma hseminormal
    (componentLongestUnit q hq H) (componentLongestUnit_val q hq H)
  refine ⟨hsq, ?_⟩
  intro a
  exact (hconj a).trans (same_component_inner q H hH f hsimple
    (componentLongestUnit q hq H) (componentLongestUnit_val q hq H) a)
end Component
end Feit.E6TwistedAntiA3InnerR54
