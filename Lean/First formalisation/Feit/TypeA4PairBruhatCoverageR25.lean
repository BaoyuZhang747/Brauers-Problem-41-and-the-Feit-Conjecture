import Feit.TypeA4PairArbitraryNormalizerBruhatR24

/-! Every element of the same root-generated matrix group lies in a literal
B N B cell. The simple two-cell law and actual generation derive coverage;
no quotient injectivity, Coxeter presentation or original Carter model is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairBruhatCoverageR25
open TypeA4PairIntegralRootMatricesR21 TypeA4PairSignedWeylActionR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairCorootTorusR21
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairTorusWeylSubgroupR23 TypeA4PairSimpleDoubleCosetR23
open TypeA4PairArbitraryNormalizerBruhatR24

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem exists_bruhat (g : (Matrix Index Index k)ˣ) (hg : g ∈ rootGenerated k) :
    ∃ x ∈ positiveB k, ∃ n ∈ matrixN k, ∃ y ∈ positiveB k, g = x * n * y := by
  let S : (Matrix Index Index k)ˣ → Prop := fun g =>
    ∃ x ∈ positiveB k, ∃ n ∈ matrixN k, ∃ y ∈ positiveB k, g = x * n * y
  have hOne : S 1 :=
    ⟨1, (positiveB k).one_mem, 1, (matrixN k).one_mem,
      1, (positiveB k).one_mem, by simp⟩
  have hB (u : (Matrix Index Index k)ˣ) (hu : u ∈ positiveB k) :
      ∀ z, S z → S (u * z) := by
    rintro z ⟨x, hx, n, hn, y, hy, rfl⟩
    refine ⟨u * x, (positiveB k).mul_mem hu hx, n, hn, y, hy, ?_⟩
    simp only [mul_assoc]
  have hSimple (i : Fin 8) : ∀ z, S z → S (simpleUnit k i * z) := by
    rintro z ⟨x, hx, n, hn, y, hy, rfl⟩
    rcases simpleUnit_positiveB_normalizer k i n hn x hx with h | h
    · obtain ⟨b, hb, c, hc, he⟩ := h
      refine ⟨b, hb, simpleUnit k i * n,
        (matrixN k).mul_mem (simpleUnit_mem_matrixN k i) hn,
        c * y, (positiveB k).mul_mem hc hy, ?_⟩
      calc
        _ = (simpleUnit k i * x * n) * y := by simp only [mul_assoc]
        _ = _ := by rw [he]; simp only [mul_assoc]
    · obtain ⟨b, hb, c, hc, he⟩ := h
      refine ⟨b, hb, n, hn, c * y, (positiveB k).mul_mem hc hy, ?_⟩
      calc
        _ = (simpleUnit k i * x * n) * y := by simp only [mul_assoc]
        _ = _ := by rw [he]; simp only [mul_assoc]
  let H : Subgroup (Matrix Index Index k)ˣ :=
    { carrier := {u | (∀ z, S z → S (u * z)) ∧ (∀ z, S z → S (u⁻¹ * z))}
      one_mem' := by
        constructor <;> intro z hz <;> simpa only [inv_one, one_mul] using hz
      mul_mem' := by
        intro u v hu hv
        constructor
        · intro z hz
          simpa only [mul_assoc] using hu.1 _ (hv.1 _ hz)
        · intro z hz
          simpa only [mul_inv_rev, mul_assoc] using hv.2 _ (hu.2 _ hz)
      inv_mem' := by
        intro u hu
        refine ⟨hu.2, ?_⟩
        simpa only [inv_inv] using hu.1 }
  have hBH : positiveB k ≤ H := by
    intro u hu
    exact ⟨hB u hu, hB u⁻¹ ((positiveB k).inv_mem hu)⟩
  have hTH : matrixTorus k ≤ H :=
    (show matrixTorus k ≤ positiveB k from le_sup_left).trans hBH
  have hWH : simpleWeylGenerated k ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro u ⟨i, rfl⟩
    refine ⟨hSimple i, ?_⟩
    intro z hz
    have hsq : simpleUnit k i ^ 2 ∈ positiveB k := by
      rw [simpleUnit_sq_coroot]
      exact corootUnit_mem_positiveB k i (-1)
    have h := hB _ ((positiveB k).inv_mem hsq) _ (hSimple i z hz)
    simpa only [pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h
  have hG : rootGenerated k ≤ H := by
    rw [rootGenerated_eq_positiveB_sup_matrixN]
    exact sup_le hBH (sup_le hTH hWH)
  have h := (hG hg).1 1 hOne
  simpa only [mul_one] using h

theorem mem_rootGenerated_iff_bruhat (g : (Matrix Index Index k)ˣ) :
    g ∈ rootGenerated k ↔
      ∃ x ∈ positiveB k, ∃ n ∈ matrixN k, ∃ y ∈ positiveB k, g = x * n * y := by
  constructor
  · exact exists_bruhat k g
  · rintro ⟨x, hx, n, hn, y, hy, rfl⟩
    exact (rootGenerated k).mul_mem
      ((rootGenerated k).mul_mem (positiveB_le_rootGenerated k hx)
        (matrixN_le_rootGenerated k hn)) (positiveB_le_rootGenerated k hy)

end Feit.TypeA4PairBruhatCoverageR25
