import Feit.ConductorWidthUnitaryGroup
import Feit.ConductorWidthOuterCentralizer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The actual outer involution extension SU3(q) semidirect C2 and its
literal parity homomorphism. The normal kernel, quotient and centralizer
are identified from the proved original matrix automorphism. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]

def graphAction : Multiplicative (ZMod 2) →* MulAut (SU3 q) where
  toFun z := if z.toAdd = 0 then 1 else graphInvolution q
  map_one' := by simp
  map_mul' z w := by
    change (if z.toAdd + w.toAdd = 0 then 1 else graphInvolution q) =
      (if z.toAdd = 0 then 1 else graphInvolution q) *
        (if w.toAdd = 0 then 1 else graphInvolution q)
    have hz : z.toAdd = 0 ∨ z.toAdd = 1 :=
      (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
    have hw : w.toAdd = 0 ∨ w.toAdd = 1 :=
      (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
    rcases hz with hz | hz <;> rcases hw with hw | hw <;>
      simp [hz, hw, show (1 + 1 : ZMod 2) = 0 by decide, ← pow_two, graph_square]

@[simp] theorem graphAction_one :
    graphAction q (Multiplicative.ofAdd (1 : ZMod 2)) = graphInvolution q := by
  simp [graphAction]

abbrev Outer := SU3 q ⋊[graphAction q] Multiplicative (ZMod 2)

def parity : Outer q →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom

theorem parity_surjective : Function.Surjective (parity q) :=
  SemidirectProduct.rightHom_surjective

def baseEquiv : SU3 q ≃* (parity q).ker :=
  (MonoidHom.ofInjective (SemidirectProduct.inl_injective :
    Function.Injective (SemidirectProduct.inl : SU3 q → Outer q))).trans
      (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)

@[simp] theorem baseEquiv_val (g : SU3 q) :
    (baseEquiv q g).val = (SemidirectProduct.inl g : Outer q) := rfl

def parityQuotient : Outer q ⧸ (parity q).ker ≃* Multiplicative (ZMod 2) :=
  QuotientGroup.quotientKerEquivOfSurjective (parity q) (parity_surjective q)

theorem base_centralizer (hq : Admissible q) :
    Subgroup.centralizer ((parity q).ker : Set (Outer q)) = ⊥ := by
  change Subgroup.centralizer
    ((SemidirectProduct.rightHom : Outer q →* Multiplicative (ZMod 2)).ker :
      Set (Outer q)) = ⊥
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
  apply ConductorWidth.centralizer_binary_semidirect_eq_bot (graphAction q)
    (center_eq_bot q hq)
  rw [graphAction_one]
  exact graph_not_inner_range q

end Feit.ConductorWidthUnitary
