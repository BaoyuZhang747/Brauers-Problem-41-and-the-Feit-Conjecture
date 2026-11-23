import Feit.TypeA4PairSimpleParabolicR23
import Feit.TypeA4PairPositiveBNontrivialR23

/-! Original right-coset representatives for the local minimal parabolic.
The B cell is indexed by none, and B*N_i*X_i(s) by some s. Coverage and
distinctness follow from the actual matrix relations and forbidden entry. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairSimpleParabolicCoordinatesR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairRankOneConjugationR21 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveTorusSubgroupR23 TypeA4PairPositiveBNontrivialR23
open TypeA4PairSimpleDoubleCosetR23 TypeA4PairSimpleParabolicR23

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

def rightRepresentative (i : Fin 8) : Option k → (Matrix Index Index k)ˣ
  | none => 1
  | some s => simpleUnit k i * rootHom k i (Multiplicative.ofAdd s)

theorem rootHom_mem_positiveB (i : Fin 8) (s : k) :
    rootHom k i (Multiplicative.ofAdd s) ∈ positiveB k :=
  (show positiveGenerated k ≤ positiveB k from le_sup_right)
    (root_mem_positiveGenerated k i s)

theorem simpleUnit_not_mem_positiveB (i : Fin 8) : simpleUnit k i ∉ positiveB k := by
  intro h
  exact simpleUnit_not_mem_normalizer_positiveB k i ((positiveB k).le_normalizer h)

theorem simpleUnit_rootHom_not_mem_positiveB (i : Fin 8) (s : k) :
    simpleUnit k i * rootHom k i (Multiplicative.ofAdd s) ∉ positiveB k := by
  intro h
  apply simpleUnit_not_mem_positiveB k i
  have h' := (positiveB k).mul_mem h
    ((positiveB k).inv_mem (rootHom_mem_positiveB k i s))
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using h'

theorem simpleUnit_mul_positiveB_factor (i : Fin 8)
    (b : (Matrix Index Index k)ˣ) (hb : b ∈ positiveB k) :
    ∃ v ∈ positiveB k, ∃ s : k,
      simpleUnit k i * b = v * simpleUnit k i * rootHom k i (Multiplicative.ofAdd s) := by
  obtain ⟨v, hv, s, he⟩ := simpleUnit_positiveB_conjugation_factor k i b hb
  have hX : simpleUnit k i * rootHom k i (Multiplicative.ofAdd (-s)) *
      (simpleUnit k i)⁻¹ = oppositeRootHom k i (Multiplicative.ofAdd s) := by
    simpa only [neg_neg] using simpleUnit_rootHom_conjugation k i (-s)
  refine ⟨v, hv, -s, ?_⟩
  calc
    simpleUnit k i * b =
        (simpleUnit k i * b * (simpleUnit k i)⁻¹) * simpleUnit k i := by
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = (v * oppositeRootHom k i (Multiplicative.ofAdd s)) * simpleUnit k i := by
      rw [he]
    _ = v * simpleUnit k i * rootHom k i (Multiplicative.ofAdd (-s)) := by
      rw [← hX]
      simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem rightRepresentative_mem (i : Fin 8) (s : Option k) :
    rightRepresentative k i s ∈ simpleParabolic k i := by
  cases s with
  | none => exact (simpleParabolic k i).one_mem
  | some s =>
      exact (simpleParabolic k i).mul_mem (simpleUnit_mem_simpleParabolic k i)
        (positiveB_le_simpleParabolic k i (rootHom_mem_positiveB k i s))

theorem mem_simpleParabolic_right_iff (i : Fin 8) (g : (Matrix Index Index k)ˣ) :
    g ∈ simpleParabolic k i ↔
      ∃ s : Option k, ∃ b ∈ positiveB k, g = b * rightRepresentative k i s := by
  constructor
  · intro hg
    rcases (mem_simpleParabolic_iff k i g).mp hg with hg | ⟨x, hx, y, hy, rfl⟩
    · refine ⟨none, g, hg, ?_⟩
      simp only [rightRepresentative, mul_one]
    · obtain ⟨v, hv, s, he⟩ := simpleUnit_mul_positiveB_factor k i y hy
      refine ⟨some s, x * v, (positiveB k).mul_mem hx hv, ?_⟩
      change x * simpleUnit k i * y = (x * v) *
        (simpleUnit k i * rootHom k i (Multiplicative.ofAdd s))
      rw [mul_assoc, he]
      simp only [mul_assoc]
  · rintro ⟨s, b, hb, rfl⟩
    exact (simpleParabolic k i).mul_mem (positiveB_le_simpleParabolic k i hb)
      (rightRepresentative_mem k i s)

theorem rightRepresentative_rel_iff (i : Fin 8) (s t : Option k) :
    rightRepresentative k i t * (rightRepresentative k i s)⁻¹ ∈ positiveB k ↔ s = t := by
  cases s with
  | none =>
      cases t with
      | none =>
          constructor
          · intro _; rfl
          · intro _
            simpa only [rightRepresentative, inv_one, mul_one] using (positiveB k).one_mem
      | some t =>
          constructor
          · intro h
            exact (simpleUnit_rootHom_not_mem_positiveB k i t
              (by simpa only [rightRepresentative, inv_one, mul_one] using h)).elim
          · intro h; cases h
  | some s =>
      cases t with
      | none =>
          constructor
          · intro h
            have h' := (positiveB k).inv_mem h
            exact (simpleUnit_rootHom_not_mem_positiveB k i s
              (by simpa only [rightRepresentative, one_mul, inv_inv] using h')).elim
          · intro h; cases h
      | some t =>
          have he : rightRepresentative k i (some t) *
              (rightRepresentative k i (some s))⁻¹ =
                oppositeRootHom k i (Multiplicative.ofAdd (-(t - s))) := by
            change (simpleUnit k i * rootHom k i (Multiplicative.ofAdd t)) *
              (simpleUnit k i * rootHom k i (Multiplicative.ofAdd s))⁻¹ = _
            calc
              _ = simpleUnit k i *
                  (rootHom k i (Multiplicative.ofAdd t) *
                    (rootHom k i (Multiplicative.ofAdd s))⁻¹) * (simpleUnit k i)⁻¹ := by
                simp only [mul_inv_rev, mul_assoc]
              _ = simpleUnit k i * rootHom k i (Multiplicative.ofAdd (t - s)) *
                  (simpleUnit k i)⁻¹ := by
                simp only [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, MonoidHom.map_inv]
              _ = _ := simpleUnit_rootHom_conjugation k i (t - s)
          constructor
          · intro h
            rw [he, oppositeRootHom_mem_positiveB_iff] at h
            exact congrArg some (sub_eq_zero.mp (neg_eq_zero.mp h)).symm
          · intro h
            have hst : s = t := Option.some.inj h
            subst t
            rw [mul_inv_cancel]
            exact (positiveB k).one_mem

end Feit.TypeA4PairSimpleParabolicCoordinatesR23
