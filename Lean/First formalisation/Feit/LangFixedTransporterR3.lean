import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Descent of actual transporters by explicit Lang solvability on the
actual stabilizer. Stabilizer preservation follows from a fixed point and
action compatibility. This proves the group calculation, not a general
Lang theorem for algebraic groups. -/

noncomputable section
namespace Feit.LangFixedTransporterR3

variable {G : Type*} [Group G]

/-- The actual fixed subgroup of an automorphism, using the equalizer subgroup. -/
def fixedSubgroup (φ : G ≃* G) : Subgroup G :=
  φ.toMonoidHom.eqLocus (MonoidHom.id G)

@[simp] theorem mem_fixedSubgroup (φ : G ≃* G) (g : G) :
    g ∈ fixedSubgroup φ ↔ φ g = g := Iff.rfl

/-- The orientation of the Lang map used in the transporter correction. -/
def lang (φ : G ≃* G) (g : G) : G := g⁻¹ * φ g

section Transport
variable {H : Type*} [Group H] (φ : G ≃* G) (ψ : H ≃* H) (e : H ≃* G)

/-- Lang solvability transports through an actual equivariant group isomorphism. -/
theorem lang_surjective_of_equivariant_equiv
    (he : ∀ h, φ (e h) = e (ψ h))
    (hLang : Function.Surjective (lang ψ)) : Function.Surjective (lang φ) := by
  intro g
  obtain ⟨h, hh⟩ := hLang (e.symm g)
  refine ⟨e h, ?_⟩
  change (e h)⁻¹ * φ (e h) = g
  rw [he, ← map_inv, ← map_mul]
  change e (lang ψ h) = g
  rw [hh, e.apply_symm_apply]

end Transport

section Action
variable {X : Type*} [MulAction G X] (φ : G ≃* G) (τ : X ≃ X)
  (hcompat : ∀ g z, τ (g • z) = φ g • τ z)
  (x : X) (hx : τ x = x)

include hcompat hx

/-- Fixedness of x forces its actual stabilizer to be preserved both ways. -/
theorem automorphism_mem_stabilizer_iff (g : G) :
    φ g ∈ MulAction.stabilizer G x ↔ g ∈ MulAction.stabilizer G x := by
  simp only [MulAction.mem_stabilizer_iff]
  have he := hcompat g x
  rw [hx] at he
  constructor
  · intro h
    apply τ.injective
    rw [he, h, hx]
  · intro h
    rw [← he, h, hx]

/-- The induced automorphism of the actual point stabilizer. -/
def stabilizerAut : MulAction.stabilizer G x ≃* MulAction.stabilizer G x where
  toFun s := ⟨φ s.val, (automorphism_mem_stabilizer_iff φ τ hcompat x hx s.val).mpr s.property⟩
  invFun s := ⟨φ.symm s.val, by
    apply (automorphism_mem_stabilizer_iff φ τ hcompat x hx (φ.symm s.val)).mp
    simpa only [φ.apply_symm_apply] using s.property⟩
  left_inv s := Subtype.ext (φ.symm_apply_apply s.val)
  right_inv s := Subtype.ext (φ.apply_symm_apply s.val)
  map_mul' s t := Subtype.ext (map_mul φ s.val t.val)

@[simp] theorem stabilizerAut_val (s : MulAction.stabilizer G x) :
    (stabilizerAut φ τ hcompat x hx s).val = φ s.val := rfl

/-- The Frobenius discrepancy of an actual transporter stabilizes x. -/
theorem transporter_discrepancy_mem (y : X) (hy : τ y = y)
    (g : G) (hg : g • x = y) : g⁻¹ * φ g ∈ MulAction.stabilizer G x := by
  have hFg : φ g • x = y := by
    rw [← hx, ← hcompat, hg, hy]
  rw [MulAction.mem_stabilizer_iff, mul_smul, hFg, ← hg, inv_smul_smul]

/-- The exact correction formula, with a given actual Lang solution.
The correction is g*s^-1 for the orientation s^-1*F(s). -/
theorem corrected_transporter_fixed (g : G) (s : MulAction.stabilizer G x)
    (hs : (lang (stabilizerAut φ τ hcompat x hx) s).val = g⁻¹ * φ g) :
    φ (g * (s : G)⁻¹) = g * (s : G)⁻¹ := by
  change (s : G)⁻¹ * φ (s : G) = g⁻¹ * φ g at hs
  have hφg : φ g = g * ((s : G)⁻¹ * φ (s : G)) := by
    rw [hs, mul_inv_cancel_left]
  rw [map_mul, map_inv, hφg]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- A fixed transporter is constructed from actual stabilizer Lang solvability.
The original transporter and both fixed points remain unchanged. -/
theorem exists_fixed_transporter (y : X) (hy : τ y = y)
    (g : G) (hg : g • x = y)
    (hLang : Function.Surjective (lang (stabilizerAut φ τ hcompat x hx))) :
    ∃ u : fixedSubgroup φ, (u : G) • x = y := by
  let c : MulAction.stabilizer G x :=
    ⟨g⁻¹ * φ g, transporter_discrepancy_mem φ τ hcompat x hx y hy g hg⟩
  obtain ⟨s, hs⟩ := hLang c
  have hfixed : φ (g * (s : G)⁻¹) = g * (s : G)⁻¹ :=
    corrected_transporter_fixed φ τ hcompat x hx g s (congrArg Subtype.val hs)
  refine ⟨⟨g * (s : G)⁻¹, hfixed⟩, ?_⟩
  change (g * (s : G)⁻¹) • x = y
  rw [mul_smul, MulAction.mem_stabilizer_iff.mp
    ((MulAction.stabilizer G x).inv_mem s.property), hg]

/-- For fixed points, actual orbit membership descends to the fixed group
once Lang surjectivity has been established on the actual stabilizer. -/
theorem mem_orbit_fixed_iff (y : X) (hy : τ y = y)
    (hLang : Function.Surjective (lang (stabilizerAut φ τ hcompat x hx))) :
    y ∈ MulAction.orbit (fixedSubgroup φ) x ↔ y ∈ MulAction.orbit G x := by
  constructor
  · exact MulAction.mem_orbit_of_mem_orbit_subgroup
  · rintro ⟨g, hg⟩
    obtain ⟨u, hu⟩ := exists_fixed_transporter φ τ hcompat x hx y hy g hg hLang
    exact ⟨u, hu⟩

end Action
end Feit.LangFixedTransporterR3
