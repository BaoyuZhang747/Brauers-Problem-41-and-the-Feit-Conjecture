import Feit.ConductorWidthWeilSimilitude
import Feit.ConductorWidthWeilSymplectic

/-! The actual norm similitude conjugates the full symplectic group.
Its action on Heisenberg automorphisms uses the same literal norm lift. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]

def normVector (a : (ZMod q)ˣ) : Space q ≃ₗ[ZMod q] Space q where
  toFun v := (normLift q a : QuadraticField q) • v
  invFun v := ((normLift q a)⁻¹ : (QuadraticField q)ˣ) • v
  left_inv v := by simp only [Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  right_inv v := by simp only [Units.smul_def, smul_smul, Units.mul_inv, one_smul]
  map_add' := smul_add _
  map_smul' c v := by
    change (normLift q a : QuadraticField q) • (c • v) =
      c • ((normLift q a : QuadraticField q) • v)
    exact smul_comm _ _ _

theorem normVector_form (a : (ZMod q)ˣ) (v w : Space q) :
    symplectic q (normVector q a v) (normVector q a w) =
      (a : ZMod q) * symplectic q v w := symplectic_scaled q a v w

theorem normVector_conj_mem (a : (ZMod q)ˣ) (e : Space q ≃ₗ[ZMod q] Space q) :
    MulAut.conj (normVector q a) e ∈ symplecticSubgroup q ↔ e ∈ symplecticSubgroup q := by
  constructor
  · intro he v w
    have h := he (normVector q a v) (normVector q a w)
    change symplectic q
      (normVector q a (e ((normVector q a).symm (normVector q a v))))
      (normVector q a (e ((normVector q a).symm (normVector q a w)))) = _ at h
    simp only [LinearEquiv.symm_apply_apply, normVector_form] at h
    exact mul_left_cancel₀ (Units.ne_zero a) h
  · intro he v w
    change symplectic q (normVector q a (e ((normVector q a).symm v)))
      (normVector q a (e ((normVector q a).symm w))) = _
    rw [normVector_form, he]
    have h := normVector_form q a ((normVector q a).symm v) ((normVector q a).symm w)
    simpa only [LinearEquiv.apply_symm_apply] using h.symm

def normSymp (a : (ZMod q)ˣ) : MulAut (Symp q) :=
  FiniteHeisenbergIsomorphismR3.restriction (symplecticSubgroup q) (symplecticSubgroup q)
    (MulAut.conj (normVector q a)) (normVector_conj_mem q a)

theorem normSymp_vector (a : (ZMod q)ˣ) (g : Symp q) (v : Space q) :
    sympVector q (normSymp q a g) v =
      normVector q a (sympVector q g ((normVector q a).symm v)) := rfl

theorem normSimilitude_symp (a : (ZMod q)ˣ) (g : Symp q) (h : Heisenberg q) :
    normSimilitude q a (sympAction q g h) =
      sympAction q (normSymp q a g) (normSimilitude q a h) := by
  apply Heisenberg.ext
  · change normVector q a (g.val h.vector) =
      normVector q a (g.val ((normVector q a).symm (normVector q a h.vector)))
    rw [LinearEquiv.symm_apply_apply]
  · rfl

theorem normSymp_unitary (a : (ZMod q)ˣ) (g : GU3 q) :
    normSymp q a (unitarySymp q g) = unitarySymp q g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have h := congrArg Heisenberg.vector
    (normSimilitude_unitary q a g (lift q ((normVector q a).symm v)))
  change normVector q a (g.val.val.mulVec ((normVector q a).symm v)) =
    g.val.val.mulVec (normVector q a ((normVector q a).symm v)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

end Feit.ConductorWidthWeil
