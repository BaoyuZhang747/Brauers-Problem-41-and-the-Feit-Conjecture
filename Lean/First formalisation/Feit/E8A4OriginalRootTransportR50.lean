import Feit.TypeA4PairRootWordCoverageR22

/-! Transport the retained norm-two model through the SAME normalized original
simple-root basis and its reflection covariance. Original reverse word coverage
is the precise MT A.11 input. No norm-two/root identification is assumed. -/
noncomputable section
namespace Feit.E8A4OriginalRootTransportR50
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairRootWordCoverageR22

variable {A : Type*} [AddCommGroup A]

def originalWord (reflection : Fin 8 → Equiv.Perm A) (w : List (Fin 8)) : Equiv.Perm A :=
  (w.reverse.map reflection).prod

theorem originalWord_cons (reflection : Fin 8 → Equiv.Perm A)
    (i : Fin 8) (w : List (Fin 8)) :
    originalWord reflection (i :: w) = originalWord reflection w * reflection i := by
  simp [originalWord, List.reverse_cons, List.map_append, List.prod_append]

variable (e : glued ≃+ A) (reflection : Fin 8 → Equiv.Perm A)
  (hreflection : ∀ i x, e (simpleReflection i x) = reflection i (e x))

include hreflection in
theorem original_word_covariance (w : List (Fin 8)) (x : glued) :
    e (wordAction w x) = originalWord reflection w (e x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [wordAction_cons, originalWord_cons, LinearEquiv.mul_apply, Equiv.Perm.mul_apply,
      ih, hreflection]

theorem model_word_norm (w : List (Fin 8)) (x : glued) :
    pairForm (wordAction w x).val (wordAction w x).val = pairForm x.val x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [wordAction_cons, LinearEquiv.mul_apply, ih, simpleReflection_isometry]

variable (roots : Set A)
  (hbase : ∀ i, e (basisRoot i).val ∈ roots)
  (hstable : ∀ i x, x ∈ roots → reflection i x ∈ roots)
  (hcoverage : ∀ x ∈ roots, ∃ w : List (Fin 8), ∃ i : Fin 8,
    x = originalWord reflection w (e (basisRoot i).val))

include hstable in
theorem original_word_root (w : List (Fin 8)) (x : A) (hx : x ∈ roots) :
    originalWord reflection w x ∈ roots := by
  induction w generalizing x with
  | nil => exact hx
  | cons i w ih =>
    rw [originalWord_cons, Equiv.Perm.mul_apply]
    exact ih _ (hstable i x hx)

include hreflection hbase hstable in
theorem original_model_root (r : Root) : e r.val ∈ roots := by
  obtain ⟨w, i, hi⟩ := exists_word_basisRoot r
  rw [hi, original_word_covariance e reflection hreflection]
  exact original_word_root reflection roots hstable w _ (hbase i)

include hreflection hbase hstable hcoverage in
/-- Exact root membership in the original lattice, derived in both directions. -/
theorem original_root_iff (x : glued) :
    e x ∈ roots ↔ pairForm x.val x.val = 2 := by
  constructor
  · intro hx
    obtain ⟨w, i, hi⟩ := hcoverage (e x) hx
    have hxw : x = wordAction w (basisRoot i).val := e.injective
      (hi.trans (original_word_covariance e reflection hreflection w _).symm)
    rw [hxw, model_word_norm]
    exact (basisRoot i).property
  · intro hx
    exact original_model_root e reflection hreflection roots hbase hstable ⟨x, hx⟩

include hreflection hbase hstable hcoverage in
/-- A norm on the SAME original lattice is identified via its given basis
isometry. This does not introduce a separately chosen root set. -/
theorem original_norm_two_iff (norm : A → ℚ)
    (hnorm : ∀ x : glued, norm (e x) = pairForm x.val x.val) (a : A) :
    a ∈ roots ↔ norm a = 2 := by
  obtain ⟨x, rfl⟩ := e.surjective a
  rw [hnorm]
  exact original_root_iff e reflection hreflection roots hbase hstable hcoverage x

set_option pp.maxSteps 20000 in
#check originalWord
set_option pp.maxSteps 20000 in
#check originalWord_cons
set_option pp.maxSteps 20000 in
#check original_word_covariance
set_option pp.maxSteps 20000 in
#check model_word_norm
set_option pp.maxSteps 20000 in
#check original_word_root
set_option pp.maxSteps 20000 in
#check original_model_root
set_option pp.maxSteps 20000 in
#check original_root_iff
set_option pp.maxSteps 20000 in
#check original_norm_two_iff
end Feit.E8A4OriginalRootTransportR50
