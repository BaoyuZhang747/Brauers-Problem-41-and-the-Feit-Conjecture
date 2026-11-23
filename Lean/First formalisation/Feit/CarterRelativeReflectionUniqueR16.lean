import Feit.FiniteOrderLineDisplacementR16
import Feit.CarterRelativeWallNegationR16

/-! Uniqueness of the actual relative wall action on a given quotient line.
Finite order is derived from the original finite Weyl group, on every
quotient vector. No metric or normalized Gamma root system is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRelativeReflectionUniqueR16
open CarterSplitRootCarrierR14 CarterRelativeActionR14
open CarterRelativeWallDisplacementR16 CarterRelativeWallNegationR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem mul_symm_mk (J : Finset I) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J) (x : X) :
    (relativeEquiv C J w hw * (relativeEquiv C J v hv).symm)
      ((C.rootSpan J).mkQ x) =
      (C.rootSpan J).mkQ ((C.rootWeyl (w * v⁻¹)) • x) := by
  change (C.rootSpan J).mkQ ((C.rootWeyl w) • ((C.rootWeyl v⁻¹) • x)) = _
  rw [map_mul, mul_smul]

theorem mul_symm_pow_mk (J : Finset I) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J) (n : ℕ) (x : X) :
    ((relativeEquiv C J w hw * (relativeEquiv C J v hv).symm) ^ n)
      ((C.rootSpan J).mkQ x) =
      (C.rootSpan J).mkQ ((C.rootWeyl ((w * v⁻¹) ^ n)) • x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, mul_symm_mk]
    simp only [pow_succ', map_mul, mul_smul]

theorem mul_symm_finiteOrder (J : Finset I) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J) :
    IsOfFinOrder (relativeEquiv C J w hw * (relativeEquiv C J v hv).symm) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf (w * v⁻¹), orderOf_pos _, ?_⟩
  apply LinearEquiv.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro x
  change ((relativeEquiv C J w hw * (relativeEquiv C J v hv).symm) ^
    orderOf (w * v⁻¹)) ((C.rootSpan J).mkQ x) = _
  rw [mul_symm_pow_mk, pow_orderOf_eq_one, map_one, one_smul]
  rfl

theorem eq_of_negating_line (J : Finset I) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J)
    (r : X ⧸ C.rootSpan J)
    (hwr : relativeEquiv C J w hw r = -r) (hvr : relativeEquiv C J v hv r = -r)
    (hwline : ∀ q, relativeEquiv C J w hw q - q ∈ Submodule.span ℚ {r})
    (hvline : ∀ q, relativeEquiv C J v hv q - q ∈ Submodule.span ℚ {r}) :
    relativeEquiv C J w hw = relativeEquiv C J v hv :=
  FiniteOrderLineDisplacementR16.eq_of_negating_line _ _ r hwr hvr hwline hvline
    (mul_symm_finiteOrder C J w v hw hv)

theorem wall_eq_of_same_line (longest longest' : SubsystemLongestChoices C)
    (base base' : P.Base) (J : Finset I) (a a' : I)
    (hJa : insert a J ⊆ base.support) (hJa' : insert a' J ⊆ base'.support)
    (haJ : a ∉ J) (haJ' : a' ∉ J)
    (hw : C.imageSimple (wall C longest base J a) J = J)
    (hv : C.imageSimple (wall C longest' base' J a') J = J)
    (hsq : wall C longest base J a ^ 2 = 1)
    (hsq' : wall C longest' base' J a' ^ 2 = 1)
    (hline : Submodule.span ℚ {relativeRoot C J a} =
      Submodule.span ℚ {relativeRoot C J a'}) :
    relativeEquiv C J (wall C longest base J a) hw =
      relativeEquiv C J (wall C longest' base' J a') hv := by
  have hmem : relativeRoot C J a ∈ Submodule.span ℚ {relativeRoot C J a'} := by
    rw [← hline]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hneg : relativeEquiv C J (wall C longest' base' J a') hv
      (relativeRoot C J a) = -relativeRoot C J a := by
    rw [← hc, map_smul, wall_relativeRoot_neg C longest' base' J a' hJa' haJ' hv hsq',
      smul_neg]
  apply eq_of_negating_line C J _ _ hw hv (relativeRoot C J a)
    (wall_relativeRoot_neg C longest base J a hJa haJ hw hsq) hneg
    (wall_relativeEquiv_sub_mem_span C longest base J a hJa hw)
  intro q
  rw [hline]
  exact wall_relativeEquiv_sub_mem_span C longest' base' J a' hJa' hv q

end Feit.CarterRelativeReflectionUniqueR16
