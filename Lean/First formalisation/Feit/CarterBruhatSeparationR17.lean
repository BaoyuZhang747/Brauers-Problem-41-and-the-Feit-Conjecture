import Feit.CarterBruhatCoverageR15
import Feit.CoinducedDoubleCosetDecompositionR16

/-! Distinct original Weyl elements give distinct B double cosets. The proof
uses the literal BN multiplication alternative and the actual normalizer
quotient; no Bruhat separation or multiplicative section is assumed. -/
noncomputable section
namespace Feit.CarterBruhatSeparationR17
open CarterSplitRootCarrierR14 CoinducedDoubleCosetDecompositionR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem cell_lift (n : D.N) (w : D.W)
    (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w) :
    cellOf D.B (n : G) = cellOf D.B (C.representative w) := by
  obtain ⟨t, ht⟩ := CarterRepresentativeDefectR15.exists_torus_factor C n w hn
  rw [ht]
  exact cellOf_right D.B (C.representative w) ⟨t, t.property.1⟩

theorem cell_representative_mul (u v : D.W) :
    cellOf D.B (C.representative u * C.representative v) =
      cellOf D.B (C.representative (u * v)) := by
  apply cell_lift C (C.lift u * C.lift v) (u * v)
  rw [map_mul, C.lift_quotient, C.lift_quotient]

variable {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem simple_mul_cell (i : b.support) (w : D.W) (g : G)
    (hg : cellOf D.B g = cellOf D.B (C.representative w)) :
    cellOf D.B (C.representative (C.coxeter.simple i) * g) =
        cellOf D.B (C.representative (C.coxeter.simple i * w)) ∨
      cellOf D.B (C.representative (C.coxeter.simple i) * g) =
        cellOf D.B (C.representative w) := by
  obtain ⟨a, d, rfl⟩ := (cell_eq_iff D.B g (C.representative w)).mp hg
  rcases hBN.bn_bruhat i (C.lift w) a with h | h
  · left
    have hm := CarterBruhatCoverageR15.doubleCoset_mul_B C d h
    have hc : cellOf D.B
        (C.representative (C.coxeter.simple i) * ((a : G) * C.representative w * (d : G))) =
        cellOf D.B (C.representative (C.coxeter.simple i) * C.representative w) := by
      apply (cell_eq_iff D.B _ _).mpr
      simpa only [RootCoordinates.doubleCoset, Set.mem_setOf_eq, RootCoordinates.representative, mul_assoc] using hm
    exact hc.trans (cell_representative_mul C _ _)
  · right
    apply (cell_eq_iff D.B _ _).mpr
    simpa only [RootCoordinates.doubleCoset, Set.mem_setOf_eq, RootCoordinates.representative, mul_assoc] using
      CarterBruhatCoverageR15.doubleCoset_mul_B C d h

include hBN in
theorem representative_cell_injective :
    Function.Injective (fun w : D.W => cellOf D.B (C.representative w)) := by
  have haux : ∀ v w : D.W,
      cellOf D.B (C.representative v) = cellOf D.B (C.representative w) → v = w := by
    intro v
    apply C.coxeter.simple_induction_left (p := fun v => ∀ w : D.W,
      cellOf D.B (C.representative v) = cellOf D.B (C.representative w) → v = w) v
    · intro w he
      have hh : cellOf D.B (C.representative w) = cellOf D.B (1 : G) := by
        simpa only [RootCoordinates.representative, C.lift_one, Subgroup.coe_one] using he.symm
      obtain ⟨a, d, hd⟩ := (cell_eq_iff D.B _ _).mp hh
      have hb : (C.lift w : G) ∈ D.B := by
        change C.representative w ∈ D.B
        rw [hd]
        exact D.B.mul_mem (D.B.mul_mem a.property D.B.one_mem) d.property
      have hq := (QuotientGroup.eq_one_iff (N := D.B.subgroupOf D.N) (C.lift w)).mpr hb
      change QuotientGroup.mk' (D.B.subgroupOf D.N) (C.lift w) = 1 at hq
      rw [C.lift_quotient] at hq
      exact hq.symm
    · intro v i ih w he
      have hm := simple_mul_cell C hBN i w (C.representative (C.coxeter.simple i * v)) he
      have hc := cell_representative_mul C (C.coxeter.simple i) (C.coxeter.simple i * v)
      rw [C.coxeter.simple_mul_simple_cancel_left i] at hc
      rcases hm with h | h
      · have hv := ih (C.coxeter.simple i * w) (hc.symm.trans h)
        calc C.coxeter.simple i * v =
            C.coxeter.simple i * (C.coxeter.simple i * w) := congrArg _ hv
             _ = w := C.coxeter.simple_mul_simple_cancel_left i
      · have hv := ih w (hc.symm.trans h)
        have he' : cellOf D.B (C.representative v) =
            cellOf D.B (C.representative (C.coxeter.simple i * v)) :=
          (congrArg (fun z : D.W => cellOf D.B (C.representative z)) hv).trans he.symm
        exact (ih _ he').symm.trans hv
  intro v w he
  exact haux v w he

end Feit.CarterBruhatSeparationR17
