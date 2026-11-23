import Feit.CarterRepresentativeDefectR15

/-! Global Bruhat coverage from the literal original BN multiplication axiom.
This proves coverage only, not disjointness, cell cardinalities, or local Levi BN data. -/
noncomputable section
open scoped Classical
namespace Feit.CarterBruhatCoverageR15
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def covered (x : G) : Prop := ∃ n : D.N, x ∈ C.doubleCoset n

theorem doubleCoset_B_mul {n x : G} (a : D.B) (hx : x ∈ C.doubleCoset n) :
    (a : G) * x ∈ C.doubleCoset n := by
  obtain ⟨u, v, rfl⟩ := hx
  exact ⟨a * u, v, by simp only [Subgroup.coe_mul, mul_assoc]⟩

theorem doubleCoset_mul_B {n x : G} (a : D.B) (hx : x ∈ C.doubleCoset n) :
    x * (a : G) ∈ C.doubleCoset n := by
  obtain ⟨u, v, rfl⟩ := hx
  exact ⟨u, v * a, by simp only [Subgroup.coe_mul, mul_assoc]⟩

theorem covered_B_mul (a : D.B) {x : G} (hx : covered C x) :
    covered C ((a : G) * x) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, doubleCoset_B_mul C a hn⟩

variable {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem covered_simple_mul (i : b.support) {x : G} (hx : covered C x) :
    covered C (C.representative (C.coxeter.simple i) * x) := by
  obtain ⟨n, a, d, rfl⟩ := hx
  rcases hBN.bn_bruhat i n a with h | h
  · refine ⟨C.lift (C.coxeter.simple i) * n, ?_⟩
    simpa only [Subgroup.coe_mul, RootCoordinates.representative, mul_assoc] using
      doubleCoset_mul_B C d h
  · refine ⟨n, ?_⟩
    simpa only [mul_assoc] using doubleCoset_mul_B C d h

include hBN in
theorem covered_N_mul (n : D.N) {x : G} (hx : covered C x) :
    covered C ((n : G) * x) := by
  let q := QuotientGroup.mk' (D.B.subgroupOf D.N)
  have haux : ∀ w : D.W, ∀ a : D.N, q a = w →
      ∀ y : G, covered C y → covered C ((a : G) * y) := by
    intro w
    apply C.coxeter.simple_induction_left (p := fun w => ∀ a : D.N, q a = w →
      ∀ y : G, covered C y → covered C ((a : G) * y)) w
    · intro a ha y hy
      have haB : (a : G) ∈ D.B :=
        (QuotientGroup.eq_one_iff (N := D.B.subgroupOf D.N) a).mp ha
      exact covered_B_mul C ⟨a, haB⟩ hy
    · intro w i ih a ha y hy
      let d : D.N := (C.lift (C.coxeter.simple i))⁻¹ * a
      have hd : q d = w := by
        change q ((C.lift (C.coxeter.simple i))⁻¹ * a) = w
        rw [map_mul, map_inv, C.lift_quotient, ha, inv_mul_cancel_left]
      have hz := covered_simple_mul C hBN i (ih d hd y hy)
      simpa only [d, Subgroup.coe_mul, Subgroup.coe_inv,
        RootCoordinates.representative, mul_assoc, mul_inv_cancel_left] using hz
  exact haux (q n) n rfl x hx

include hBN in
theorem covered_mul {x y : G} (hx : covered C x) (hy : covered C y) :
    covered C (x * y) := by
  obtain ⟨n, a, d, rfl⟩ := hx
  have h := covered_B_mul C a (covered_N_mul C hBN n (covered_B_mul C d hy))
  simpa only [mul_assoc] using h

theorem covered_inv {x : G} (hx : covered C x) : covered C x⁻¹ := by
  obtain ⟨n, a, d, rfl⟩ := hx
  refine ⟨n⁻¹, d⁻¹, a⁻¹, ?_⟩
  simp only [Subgroup.coe_inv, mul_inv_rev, mul_assoc]

include hBN in
theorem bruhat_coverage (x : G) : covered C x := by
  let S : Subgroup G :=
    { carrier := covered C
      one_mem' := ⟨1, 1, 1, by simp⟩
      mul_mem' := fun hx hy => covered_mul C hBN hx hy
      inv_mem' := fun hx => covered_inv C hx }
  have hB : D.B ≤ S := by
    intro a ha
    exact ⟨1, ⟨a, ha⟩, 1, by simp⟩
  have hN : D.N ≤ S := by
    intro n hn
    exact ⟨⟨n, hn⟩, 1, 1, by simp⟩
  have htop : (⊤ : Subgroup G) ≤ S := by
    rw [← hBN.generated]
    exact sup_le hB hN
  exact htop (Subgroup.mem_top x)

include hBN in
theorem bruhat_representative_coverage (x : G) :
    ∃ w : D.W, x ∈ C.doubleCoset (C.representative w) := by
  obtain ⟨n, a, d, hx⟩ := bruhat_coverage C hBN x
  obtain ⟨t, ht⟩ := CarterRepresentativeDefectR15.exists_torus_factor C n
    (QuotientGroup.mk' (D.B.subgroupOf D.N) n) rfl
  refine ⟨QuotientGroup.mk' (D.B.subgroupOf D.N) n,
    a, ⟨(t : G) * d, D.B.mul_mem t.property.1 d.property⟩, ?_⟩
  rw [hx, ht]
  simp only [mul_assoc]

end Feit.CarterBruhatCoverageR15
