import Feit.ConductorWidthUnitaryTransitive
import Feit.ConductorWidthHeisPerm

/-! Actual long-root elements in the reversing-Gram SU3. A normal subgroup
containing the one prime Heisenberg central generator contains every such
root element. No simplicity or perfectness of SU3 is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def rootCoordinates (hq : Admissible q) (b : QuadraticField q)
    (hb : frob q b = -b) : H q :=
  (chart_coordinates q hq (⟨(0, b), by simp [hb]⟩ : AffineChart q)).choose

theorem rootCoordinates_entries (hq : Admissible q) (b : QuadraticField q)
    (hb : frob q b = -b) :
    entryA q (rootCoordinates q hq b hb) = 0 ∧
      entryB q (rootCoordinates q hq b hb) = b :=
  (chart_coordinates q hq (⟨(0, b), by simp [hb]⟩ : AffineChart q)).choose_spec

def rootElement (hq : Admissible q) (b : QuadraticField q)
    (hb : frob q b = -b) : reversingSU3 q :=
  reversingHeisenberg q hq (rootCoordinates q hq b hb)

theorem rootElement_matrix (hq : Admissible q) (b : QuadraticField q)
    (hb : frob q b = -b) :
    (rootElement q hq b hb).val.val = !![1, 0, b; 0, 1, 0; 0, 0, 1] := by
  have he := rootCoordinates_entries q hq b hb
  change rawMatrix q (rootCoordinates q hq b hb) = _
  simp only [rawMatrix, he.1, he.2, map_zero, neg_zero]

theorem normal_contains_central (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N)
    (c : C q) : reversingHeisenberg q hq c.val ∈ N := by
  letI : IsSimpleGroup (C q) := isSimpleGroup_of_prime_card (card_C q)
  let K : Subgroup (C q) :=
    N.comap ((reversingHeisenberg q hq).comp (C q).subtype)
  have hK : K = ⊤ := by
    rcases (inferInstance : K.Normal).eq_bot_or_eq_top with hb | ht
    · have hmem : centralGenerator q ∈ K := hc
      rw [hb] at hmem
      exact False.elim (centralGenerator_ne_one q (congrArg Subtype.val hmem))
    · exact ht
  have hmem : c ∈ K := hK ▸ Subgroup.mem_top c
  exact hmem

theorem normal_contains_root (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N)
    (b : QuadraticField q) (hb : frob q b = -b) : rootElement q hq b hb ∈ N := by
  have hu := (entryA_zero_iff q hq (rootCoordinates q hq b hb)).mp
    (rootCoordinates_entries q hq b hb).1
  exact normal_contains_central q hq N hc ⟨rootCoordinates q hq b hb, hu⟩

end Feit.ConductorWidthUnitaryHeisenberg
