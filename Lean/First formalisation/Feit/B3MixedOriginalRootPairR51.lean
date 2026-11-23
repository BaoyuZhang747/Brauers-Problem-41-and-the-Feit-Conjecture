import Feit.FieldPrimeCyclicTwelveMatricesR32
import Feit.FixedCoverCarrierLineR36
import Feit.CyclicComplementPowerR4
import Mathlib.FieldTheory.Finite.Basic

/-! Original mixed lower coordinates. The short/long (or orthogonal
long/long) root maps are the precise structural inputs. Matrix orders,
the literal product subgroup, prescribed values and Q(zeta_(4p)) are
derived here using the retained rank-one and cyclic-line proofs. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalRootPairR51
open scoped MatrixGroups

variable {F G : Type*} [Field F] [Group G] [Finite G]

theorem original_root_orders (p : ℕ) [CharP F p] (hodd : (2 : F) ≠ 0)
    (quarterRoot : SL(2, F) →* G) (hq : Function.Injective quarterRoot)
    (unipotentRoot : Multiplicative F →* G) (hv : Function.Injective unipotentRoot) :
    orderOf (quarterRoot FieldPrimeCyclicTwelveMatricesR32.quarter) = 4 ∧
    orderOf (unipotentRoot (Multiplicative.ofAdd (1 : F))) = p := by
  constructor
  · exact (orderOf_injective quarterRoot hq _).trans
      (FieldPrimeCyclicTwelveMatricesR32.quarter_order hodd)
  · exact (orderOf_injective unipotentRoot hv _).trans
      (CharP.eq F (CharP.addOrderOf_one F) (inferInstance : CharP F p))

theorem original_root_square (quarterRoot : SL(2, F) →* G) (z : G)
    (hz : quarterRoot (SL2BruhatCoordinatesR19.diagonal (-1 : F) (by simp)) = z) :
    (quarterRoot FieldPrimeCyclicTwelveMatricesR32.quarter) ^ 2 = z := by
  have hs : (FieldPrimeCyclicTwelveMatricesR32.quarter : SL(2, F)) ^ 2 =
      SL2BruhatCoordinatesR19.diagonal (-1 : F) (by simp) := by
    apply Subtype.ext
    rw [FieldPrimeCyclicTwelveMatricesR32.quarter_square,
      SL2BruhatCoordinatesR19.diagonal_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← map_pow, hs]
  exact hz

theorem original_pair_line (u v : G) (p : ℕ) (hp : 0 < p) (hodd : Odd p)
    (hu : orderOf u = 4) (hv : orderOf v = p) (huv : Commute u v)
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) p) :
    ∃ beta : (Subgroup.zpowers u ⊔ Subgroup.zpowers v : Subgroup G) →* ℂˣ,
      (beta ⟨u, Subgroup.mem_sup_left (Subgroup.mem_zpowers u)⟩ : ℂ) = Complex.I ∧
      beta ⟨v, Subgroup.mem_sup_right (Subgroup.mem_zpowers v)⟩ = zeta ∧
      characterField (fun m => (beta m : ℂ)) = cyclotomicField (4 * p) := by
  let U := Subgroup.zpowers u
  let V := Subgroup.zpowers v
  let u0 : U := ⟨u, Subgroup.mem_zpowers u⟩
  let v0 : V := ⟨v, Subgroup.mem_zpowers v⟩
  have hU : ∀ x : U, x ∈ Subgroup.zpowers u0 := by
    intro x
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
  have hV : ∀ x : V, x ∈ Subgroup.zpowers v0 := by
    intro x
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
  have hou : orderOf u0 = 4 := (Subgroup.orderOf_mk _ _).trans hu
  have hov : orderOf v0 = p := (Subgroup.orderOf_mk _ _).trans hv
  have hcop : Nat.Coprime 4 p := by
    exact (Nat.coprime_two_left.mpr hodd).pow_left 2
  have hd : Disjoint U V := by
    apply Subgroup.disjoint_of_coprime_natCard
    simpa only [U, V, CyclicComplementPowerR4.cyclic_card, hu, hv] using hcop
  have hc : ∀ x : U, ∀ y : V, Commute (x : G) (y : G) := by
    intro x y
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp x.property
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp y.property
    rw [← hi, ← hj]
    exact huv.zpow_zpow i j
  let e := FixedCoverCarrierLineR36.productEquiv U V hc hd
  let iunit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let lu := CyclicCarrierValueField.cyclicLine u0 hU iunit Complex.isPrimitiveRoot_I hou
  let lv := CyclicCarrierValueField.cyclicLine v0 hV zeta hzeta hov
  let beta : (U ⊔ V : Subgroup G) →* ℂˣ := (lu.coprod lv).comp e.symm.toMonoidHom
  have hb (a : U) (b : V) : beta (e (a, b)) = lu a * lv b := by
    simp only [beta, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, MonoidHom.coprod_apply]
  have heu : (⟨u, Subgroup.mem_sup_left (Subgroup.mem_zpowers u)⟩ : (U ⊔ V : Subgroup G)) =
      e (u0, 1) := by
    apply Subtype.ext
    simp only [e, FixedCoverCarrierLineR36.productEquiv_apply, OneMemClass.coe_one, mul_one, u0]
  have hev : (⟨v, Subgroup.mem_sup_right (Subgroup.mem_zpowers v)⟩ : (U ⊔ V : Subgroup G)) =
      e (1, v0) := by
    apply Subtype.ext
    simp only [e, FixedCoverCarrierLineR36.productEquiv_apply, OneMemClass.coe_one, one_mul, v0]
  refine ⟨beta, ?_, ?_, ?_⟩
  · rw [heu, hb, map_one, mul_one]
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (CyclicCarrierValueField.cyclicLine_generator u0 hU iunit Complex.isPrimitiveRoot_I hou)
  · rw [hev, hb, map_one, one_mul]
    exact CyclicCarrierValueField.cyclicLine_generator v0 hV zeta hzeta hov
  · change characterField (fun m => ((lu.coprod lv) (e.symm m) : ℂ)) = _
    have ht := characterField_comp_eq_of_surjective
      (fun x : U × V => (lu.coprod lv x : ℂ)) e.symm e.symm.surjective
    refine ht.trans ?_
    rw [CyclicCarrierValueField.coprod_field,
      CyclicCarrierValueField.cyclicLine_field u0 hU (by decide : 0 < 4)
        iunit Complex.isPrimitiveRoot_I hou,
      CyclicCarrierValueField.cyclicLine_field v0 hV hp zeta hzeta hov,
      cyclotomicField_sup (by decide : 0 < 4) hp, hcop.lcm_eq_mul]

end Feit.B3MixedOriginalRootPairR51
