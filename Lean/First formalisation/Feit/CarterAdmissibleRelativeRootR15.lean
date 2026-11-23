import Feit.CarterSplitRootCarrierR14

/-! Admissible ambient roots give nonzero vectors in the actual quotient by
the original simple-root span. This uses the independence of the same base,
without an injectivity or normalized relative-root-system hypothesis. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdmissibleRelativeRootR15
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem root_not_mem_span (base : P.Base) (J : Finset I) (a : I)
    (ha : a ∉ J) (hbase : insert a J ⊆ base.support) :
    P.root a ∉ C.rootSpan J := by
  have hlin : LinearIndepOn ℚ P.root (insert a (J : Set I)) :=
    base.linearIndepOn_root.mono (by
      intro x hx
      apply hbase
      simpa only [Finset.mem_insert, Finset.mem_coe, Set.mem_insert_iff] using hx)
  exact ((linearIndepOn_insert (show a ∉ (J : Set I) from ha)).mp hlin).2

theorem relativeRoot_ne_zero (base : P.Base) (J : Finset I) (a : I)
    (ha : a ∉ J) (hbase : insert a J ⊆ base.support) :
    relativeRoot C J a ≠ 0 := by
  intro hz
  apply root_not_mem_span C base J a ha hbase
  exact (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mp hz

variable (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))

theorem gamma_relativeRoot_ne_zero (a : I) (ha : a ∈ Gamma C hgeo longest J ρ) :
    relativeRoot C J a ≠ 0 := by
  obtain ⟨haJ, base, hbase, _⟩ := ha
  exact relativeRoot_ne_zero C base J a haJ hbase

theorem zero_not_mem_relativeGamma :
    (0 : X ⧸ C.rootSpan J) ∉ relativeGamma C hgeo longest J ρ := by
  rintro ⟨a, ha, hz⟩
  exact gamma_relativeRoot_ne_zero C hgeo longest J ρ a ha hz

theorem zero_not_mem_positiveRelativeGamma :
    (0 : X ⧸ C.rootSpan J) ∉ positiveRelativeGamma C hgeo longest J ρ := by
  rintro ⟨a, ha, hz⟩
  exact gamma_relativeRoot_ne_zero C hgeo longest J ρ a ha.1 hz

end Feit.CarterAdmissibleRelativeRootR15
