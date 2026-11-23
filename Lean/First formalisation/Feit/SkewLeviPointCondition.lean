import Feit.SkewLeviSemidirectAction

/-! Preservation of the literal group-point condition x^-1 F(x) in U F(U).
The subgroup U models the points of the given radical; no algebraic-group,
quotient-variety, or cohomology identification is built into the input. -/

noncomputable section
namespace Feit.SkewFixedPointAction.Data
open SkewFixedPoints SkewLeviActionRotation

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r)

def uniformSubgroup (_D : Data (X := X) H a r) (U : Subgroup X) :
    Subgroup (Fin (r + 1) → X) where
  carrier x := ∀ i, x i ∈ U
  one_mem' _ := U.one_mem
  mul_mem' hx hy i := U.mul_mem (hx i) (hy i)
  inv_mem' hx i := U.inv_mem (hx i)

variable (U : Subgroup X) (hU : ∀ h : H, ∀ x ∈ U, D.K h x ∈ U)

include hU in
theorem ambientK_preserves (h : H) (x : Fin (r + 1) → X)
    (hx : x ∈ D.uniformSubgroup U) : D.ambientK h x ∈ D.uniformSubgroup U := by
  intro i
  exact hU ((conjugationAction H a ^ i.val) h) (x i) (hx i)

include hU in
theorem rotation_preserves (x : Fin (r + 1) → X)
    (hx : x ∈ D.uniformSubgroup U) : rotation r D.sigma x ∈ D.uniformSubgroup U := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [rotation_last] using hU (CyclicQuotientActionExtension.powerElement H a) (x 0) (hx 0)
  | cast i => simpa only [rotation_castSucc] using hx i.succ

include hU in
theorem rotation_symm_preserves (x : Fin (r + 1) → X)
    (hx : x ∈ D.uniformSubgroup U) : (rotation r D.sigma).symm x ∈ D.uniformSubgroup U := by
  intro i
  cases i using Fin.cases with
  | zero =>
    have h := hU (CyclicQuotientActionExtension.powerElement H a)⁻¹
      (x (Fin.last r)) (hx (Fin.last r))
    simpa only [map_inv, MulAut.inv_apply, rotation_symm_zero] using h
  | succ i => exact hx i.castSucc

/-- Automorphisms preserving a subgroup in both directions form an actual subgroup. -/
def preservingAutomorphisms {Y : Type*} [Group Y] (L : Subgroup Y) : Subgroup (MulAut Y) where
  carrier α := ∀ x, x ∈ L ↔ α x ∈ L
  one_mem' _ := Iff.rfl
  mul_mem' {α β} hα hβ x := (hβ x).trans (hα (β x))
  inv_mem' {α} hα x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (hα (α.symm x)).symm

include hU in
theorem ambientAction_preserves (b : B) (x : Fin (r + 1) → X)
    (hx : x ∈ D.uniformSubgroup U) : D.ambientAction b x ∈ D.uniformSubgroup U := by
  let P := (preservingAutomorphisms (D.uniformSubgroup U)).comap D.ambientAction
  have hH (h : H) : (h : B) ∈ P := by
    intro y
    rw [D.ambientAction_subgroup]
    constructor
    · exact D.ambientK_preserves U hU h y
    · intro hy
      have he := D.ambientK_preserves U hU h⁻¹ (D.ambientK h y) hy
      simpa only [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_apply] using he
  have ha : a ∈ P := by
    intro y
    rw [D.ambientAction_generator]
    constructor
    · exact D.rotation_preserves U hU y
    · intro hy
      have he := D.rotation_symm_preserves U hU (rotation r D.sigma y) hy
      simpa only [MulEquiv.symm_apply_apply] using he
  exact (D.mem_of_subgroup_generator P hH ha b x).mp hx

/-- The raw point condition defining the source Deligne–Lusztig cosets. -/
def pointCondition (x : Fin (r + 1) → X) : Prop :=
  ∃ u ∈ D.uniformSubgroup U, ∃ v ∈ D.uniformSubgroup U,
    x⁻¹ * skewF r D.sigma D.ψ x = u * skewF r D.sigma D.ψ v

include hU in
theorem semidirectAction_pointCondition (g : D.Semidirect) (x : Fin (r + 1) → X)
    (hx : D.pointCondition U x) : D.pointCondition U (D.semidirectAction g x) := by
  obtain ⟨u, hu, v, hv, he⟩ := hx
  refine ⟨D.ambientAction g.right u, D.ambientAction_preserves U hU g.right u hu,
    D.ambientAction g.right v, D.ambientAction_preserves U hU g.right v hv, ?_⟩
  rw [D.semidirectAction_lang, he, map_mul, D.ambientAction_commutes_skewF]

/-- The actual finite-group permutation action restricted to the raw point locus. -/
def pointAction : D.Semidirect →* Equiv.Perm {x // D.pointCondition U x} where
  toFun g :=
    { toFun x := ⟨D.semidirectAction g x.val, D.semidirectAction_pointCondition U hU g x.val x.property⟩
      invFun x := ⟨D.semidirectAction g⁻¹ x.val, D.semidirectAction_pointCondition U hU g⁻¹ x.val x.property⟩
      left_inv x := by
        apply Subtype.ext
        change D.semidirectAction g⁻¹ (D.semidirectAction g x.val) = x.val
        rw [map_inv]
        exact (D.semidirectAction g).symm_apply_apply x.val
      right_inv x := by
        apply Subtype.ext
        change D.semidirectAction g (D.semidirectAction g⁻¹ x.val) = x.val
        rw [map_inv]
        exact (D.semidirectAction g).apply_symm_apply x.val }
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : Equiv.Perm (Fin (r + 1) → X) => f x.val) D.semidirectAction.map_one
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : Equiv.Perm (Fin (r + 1) → X) => f x.val) (D.semidirectAction.map_mul g h)

@[simp] theorem pointAction_apply (g : D.Semidirect) (x : {x // D.pointCondition U x}) :
    (D.pointAction U hU g x).val = D.semidirectAction g x.val := rfl

theorem semidirectAction_mul_right (g : D.Semidirect) (x y : Fin (r + 1) → X) :
    D.semidirectAction g (x * y) = D.semidirectAction g x * D.ambientAction g.right y := by
  simp only [semidirectAction_apply, map_mul, mul_assoc]

/-- The raw point condition is constant on each right U-coset. -/
theorem pointCondition_mul_right (x : Fin (r + 1) → X) (w : D.uniformSubgroup U)
    (hx : D.pointCondition U x) : D.pointCondition U (x * w.val) := by
  obtain ⟨u, hu, v, hv, he⟩ := hx
  refine ⟨w.val⁻¹ * u, (D.uniformSubgroup U).mul_mem
      ((D.uniformSubgroup U).inv_mem w.property) hu,
    v * w.val, (D.uniformSubgroup U).mul_mem hv w.property, ?_⟩
  simp only [mul_inv_rev, map_mul, mul_assoc]
  rw [← mul_assoc x⁻¹, he]
  simp only [mul_assoc]

end Feit.SkewFixedPointAction.Data
