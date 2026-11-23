import Feit.CarterUnipotentNormalizerR16
import Feit.CarterInversionGeneratedR15
import Feit.CarterFieldSubgroupStabilityR14

/-! An implementer of an inner power of the SAME original field action lies
in the original torus. The proof uses the derived U normalizer and the original
BN core. It does not assert that the field power is trivial or outer-faithful. -/
noncomputable section
open scoped Classical
namespace Feit.CarterInnerFieldPowerR22
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C)

include hBN pin hproduct in
theorem inner_implementer_mem_torus (ψ : MulAut G)
    (hU : D.U.map ψ.toMonoidHom = D.U)
    (hrep : ∀ w : D.W, ψ (C.representative w) = C.representative w)
    (g : G) (hinner : ψ = MulAut.conj g) : g ∈ D.T := by
  have hgU : g ∈ Subgroup.normalizer (D.U : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    have hconj : ψ.toMonoidHom = (MulAut.conj g : G →* G) := by
      ext x
      exact congrArg (fun e : MulAut G => e x) hinner
    rw [← hconj]
    exact hU
  have hgB : g ∈ D.B := by
    rwa [CarterUnipotentNormalizerR16.normalizer_U_eq_B C pin hproduct hBN] at hgU
  rw [← hBN.core]
  apply Subgroup.mem_iInf.mpr
  intro n
  let w : D.W := QuotientGroup.mk' (D.B.subgroupOf D.N) n
  rw [CarterLiftAveragesR15.conjugate_lift C D.B
    (inf_le_left.trans D.B.le_normalizer) n w rfl]
  change g ∈ D.B.map (MulAut.conj (C.representative w)).toMonoidHom
  refine ⟨g, hgB, ?_⟩
  have h := hrep w
  rw [hinner] at h
  change g * C.representative w * g⁻¹ = C.representative w at h
  have hc : g * C.representative w = C.representative w * g :=
    (mul_inv_eq_iff_eq_mul).mp h
  change C.representative w * g * (C.representative w)⁻¹ = g
  rw [← hc, mul_inv_cancel_right]

variable (F : FieldAction C pin)

include hBN hproduct in
theorem field_power_U (m : ℕ) : D.U.map (F.phi ^ m).toMonoidHom = D.U := by
  have hbase : D.U.map F.phi.toMonoidHom = D.U := by
    rw [CarterInversionGeneratedR15.U_eq_generated_positive C hBN hproduct]
    exact F.generatedRoots_map _
  induction m with
  | zero => exact Subgroup.map_id D.U
  | succ m ih =>
      have hcomp : (F.phi ^ (m + 1)).toMonoidHom =
          F.phi.toMonoidHom.comp (F.phi ^ m).toMonoidHom := by
        ext x
        exact congrArg (fun e : MulAut G => e x) (pow_succ' F.phi m)
      rw [hcomp, ← Subgroup.map_map, ih, hbase]

theorem field_power_representative (m : ℕ) (w : D.W) :
    (F.phi ^ m) (C.representative w) = C.representative w := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', MulAut.mul_apply, ih, F.fixes_representatives]

include hBN hproduct in
theorem field_power_inner_implementer_mem_torus (m : ℕ) (g : G)
    (hinner : F.phi ^ m = MulAut.conj g) : g ∈ D.T :=
  inner_implementer_mem_torus C hBN pin hproduct (F.phi ^ m)
    (field_power_U C hBN pin hproduct F m)
    (field_power_representative C pin F m) g hinner

include hBN hproduct in
theorem cyclic_field_inner_implementer_mem_torus (a : Subgroup.zpowers F.phi)
    (g : G) (hinner : a.val = MulAut.conj g) : g ∈ D.T := by
  obtain ⟨m, hm⟩ := (isOfFinOrder_of_finite F.phi).mem_powers_iff_mem_zpowers.mpr a.property
  exact field_power_inner_implementer_mem_torus C hBN pin hproduct F m g
    (hm.trans hinner)

end Feit.CarterInnerFieldPowerR22
