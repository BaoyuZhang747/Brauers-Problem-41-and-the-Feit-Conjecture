import Feit.SkewLeviCosetAction
import Feit.SkewLeviOriginalInner

/-! The source fibre product acts on the literal Lang-condition cosets, with
the same N×M formula and the full diagonal centralizer in its kernel. -/

noncomputable section
namespace Feit.SkewLeviOriginalAction
open SkewFixedPoints SkewFixedPointAction SkewLeviFiberProduct

variable {A X : Type*} [Group A] [Group X]
variable (N : Subgroup A) [N.Normal] (B : Subgroup A)
  {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r) (e : N ≃* fixedSubgroup D.F)
variable (hK : ∀ h : H, ∀ n : N,
    D.K h (e n).val = (e (conjugationAction N h.val.val n)).val)
  (ha : ∀ n : N, D.ψ (e n).val = (e (conjugationAction N a.val n)).val)
variable (U : Subgroup X) (hU : ∀ h : H, ∀ x ∈ U, D.K h x ∈ U)

/-- The original fibre product acts on the actual source point-coset set. -/
def pointCosetAction : Fiber N B →* Equiv.Perm (D.PointCosets U) :=
  (D.pointCosetAction U hU).comp (fiberToSkew N B D e hK ha).toMonoidHom

@[simp] theorem pointCosetAction_mk (g : Fiber N B) (x : Fin (r + 1) → X)
    (hx : D.pointCondition U x) :
    pointCosetAction N B D e hK ha U hU g (D.pointCosetMk U x hx) =
      D.pointCosetMk U (action N B D e hK ha g x)
        (action_pointCondition N B D e hK ha U hU g x hx) := rfl

variable (hM : N.subgroupOf B ≤ H)
  (hinner : ∀ m : N.subgroupOf B,
    D.K ⟨m.val, hM m.property⟩ = MulAut.conj (e ⟨m.val.val, m.property⟩).val)

include hM hinner in
/-- The literal normal-pair formula on cosets is derived from the tuple formula. -/
theorem pointCosetAction_normalPair (n : N) (m : N.subgroupOf B)
    (x : Fin (r + 1) → X) (hx : D.pointCondition U x) :
    (pointCosetAction N B D e hK ha U hU (normalPair N B (n, m))
      (D.pointCosetMk U x hx)).val =
      Quotient.mk'' (D.fixedEmbedding (e n) * x *
        (D.fixedEmbedding (e ⟨m.val.val, m.property⟩))⁻¹) := by
  change Quotient.mk'' (action N B D e hK ha (normalPair N B (n, m)) x) = _
  rw [action_normalPair N B D e hK ha hM hinner]

variable (hCH : centralizerInB N B ≤ H)
  (hKC : ∀ c : centralizerInB N B, D.K ⟨c.val, hCH c.property⟩ = 1)
  (hCB : Subgroup.centralizer (N : Set A) ≤ B)

include hCH hKC in
theorem pointCosetAction_fullCentralizerDiagonal (c : Subgroup.centralizer (N : Set A))
    (q : D.PointCosets U) :
    pointCosetAction N B D e hK ha U hU
      (VirtualDiagonalCentralizer.diagonalInclusion N B hCB c) q = q := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := D.pointCosetMk_surjective U q
  apply Subtype.ext
  change Quotient.mk'' (action N B D e hK ha
    (VirtualDiagonalCentralizer.diagonalInclusion N B hCB c) x) = Quotient.mk'' x
  rw [action_fullCentralizerDiagonal N B D e hK ha hCH hKC hCB]

include hCH hKC in
theorem diagonal_le_pointCosetAction_kernel :
    VirtualDiagonalCentralizer.diagonal N B hCB ≤
      (pointCosetAction N B D e hK ha U hU).ker := by
  rintro g ⟨c, rfl⟩
  apply Equiv.ext
  intro q
  exact pointCosetAction_fullCentralizerDiagonal N B D e hK ha U hU hCH hKC hCB c q

/-- The same actual action descends to Δ/diag(C_A(N)). -/
def quotientPointCosetAction : VirtualDiagonalCentralizer.Quotient N B hCB →*
    Equiv.Perm (D.PointCosets U) :=
  QuotientGroup.lift (VirtualDiagonalCentralizer.diagonal N B hCB)
    (pointCosetAction N B D e hK ha U hU)
    (diagonal_le_pointCosetAction_kernel N B D e hK ha U hU hCH hKC hCB)

@[simp] theorem quotientPointCosetAction_mk (g : Fiber N B) :
    quotientPointCosetAction N B D e hK ha U hU hCH hKC hCB
      (VirtualDiagonalCentralizer.quotientMap N B hCB g) =
        pointCosetAction N B D e hK ha U hU g := rfl

theorem quotientPointCosetAction_finite_order [Finite A]
    (g : VirtualDiagonalCentralizer.Quotient N B hCB) :
    IsOfFinOrder (quotientPointCosetAction N B D e hK ha U hU hCH hKC hCB g) := by
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, he, map_one]⟩

end Feit.SkewLeviOriginalAction
