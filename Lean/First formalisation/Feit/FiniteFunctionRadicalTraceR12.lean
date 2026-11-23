import Feit.InducedRepresentation
import Mathlib.Tactic.Group

/-! Actual radical sums on the ambient finite function space.  The diagonal
blocks of the two-sum averaging operator and its trace follow from the
literal subgroup intersection and the given representation's kernel. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteFunctionRadicalTraceR12

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]

local instance subgroupFintype (U : Subgroup G) : Fintype U := Fintype.ofFinite _

def leftRadicalSum (U : Subgroup G) : Module.End ℂ (G → V) where
  toFun f x := ∑ u : U, f ((u : G)⁻¹ * x)
  map_add' f g := by ext x; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by ext x; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

theorem leftRadicalSum_apply (U : Subgroup G) (f : G → V) (x : G) :
    leftRadicalSum U f x = ∑ u : U, f ((u : G)⁻¹ * x) := rfl

def ambient (P U W : Subgroup G) (ρ : Representation ℂ P V) :
    Module.End ℂ (G → V) :=
  (leftRadicalSum U).comp ((leftRadicalSum W).comp
    ((Representation.coindV P.subtype ρ).subtype.comp (inductionProjection P ρ)))

theorem ambient_apply (P U W : Subgroup G) (ρ : Representation ℂ P V)
    (f : G → V) (x : G) :
    ambient P U W ρ f x = (Fintype.card P : ℂ)⁻¹ •
      ∑ u : U, ∑ w : W, ∑ p : P,
        ρ p (f ((p : G)⁻¹ * ((w : G)⁻¹ * ((u : G)⁻¹ * x)))) := by
  simp only [ambient, LinearMap.comp_apply, leftRadicalSum_apply,
    Submodule.subtype_apply, inductionProjection_apply, Finset.smul_sum]

theorem diagonal_condition (p w u x : G) :
    p⁻¹ * (w⁻¹ * (u⁻¹ * x)) = x ↔ p = w⁻¹ * u⁻¹ := by
  constructor
  · intro h
    have hh : (w⁻¹ * u⁻¹) * x = p * x := by
      simpa only [mul_assoc] using (inv_mul_eq_iff_eq_mul.mp h)
    exact (mul_right_cancel hh).symm
  · intro h
    rw [h]
    group

theorem radical_diagonal_condition (P U W : Subgroup G) (hUP : U ≤ P)
    (hWP : W ⊓ P = ⊥) (u : U) (w : W) (p : P) (x : G) :
    (p : G)⁻¹ * ((w : G)⁻¹ * ((u : G)⁻¹ * x)) = x ↔
      w = 1 ∧ (p : G) = (u : G)⁻¹ := by
  rw [diagonal_condition]
  constructor
  · intro hp
    have hpu : (p : G) * (u : G) = (w : G)⁻¹ := by
      rw [hp, mul_assoc, inv_mul_cancel, mul_one]
    have hwi : (w : G)⁻¹ ∈ P := by
      rw [← hpu]
      exact P.mul_mem p.property (hUP u.property)
    have hwP : (w : G) ∈ P := by
      simpa only [inv_inv] using P.inv_mem hwi
    have hw : (w : G) ∈ W ⊓ P := ⟨w.property, hwP⟩
    rw [hWP] at hw
    have hwe : w = 1 := Subtype.ext hw
    exact ⟨hwe, by simpa only [hwe, Subgroup.coe_one, inv_one, one_mul] using hp⟩
  · rintro ⟨rfl, hp⟩
    simpa only [Subgroup.coe_one, inv_one, one_mul] using hp

theorem diagonal_sum (P U W : Subgroup G) (hUP : U ≤ P) (hWP : W ⊓ P = ⊥)
    (ρ : Representation ℂ P V) (hρ : ∀ p : P, (p : G) ∈ U → ρ p = 1)
    (u : U) (x : G) (v : V) :
    (∑ w : W, ∑ p : P,
      ρ p ((Pi.single x v : G → V) ((p : G)⁻¹ * ((w : G)⁻¹ * ((u : G)⁻¹ * x))))) = v := by
  classical
  let p0 : P := ⟨(u : G)⁻¹, P.inv_mem (hUP u.property)⟩
  rw [Finset.sum_eq_single (1 : W)]
  · rw [Finset.sum_eq_single p0]
    · have hp0 : ρ p0 = 1 := hρ p0 (U.inv_mem u.property)
      have he : (p0 : G)⁻¹ * (((1 : W) : G)⁻¹ * ((u : G)⁻¹ * x)) = x := by
        dsimp only [p0]
        simp only [Subgroup.coe_one]
        group
      rw [he, Pi.single_eq_same, hp0]
      rfl
    · intro p _ hp
      have he : (p : G)⁻¹ * ((1 : W) : G)⁻¹ * ((u : G)⁻¹ * x) ≠ x := by
        intro he
        have hh := (radical_diagonal_condition P U W hUP hWP u 1 p x).mp
          (by simpa only [mul_assoc] using he)
        exact hp (Subtype.ext hh.2)
      have he' : (p : G)⁻¹ * (((1 : W) : G)⁻¹ * ((u : G)⁻¹ * x)) ≠ x := by
        simpa only [mul_assoc] using he
      rw [Pi.single_eq_of_ne he', map_zero]
    · simp
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro p _
    have he : (p : G)⁻¹ * ((w : G)⁻¹ * ((u : G)⁻¹ * x)) ≠ x := by
      intro he
      exact hw ((radical_diagonal_condition P U W hUP hWP u w p x).mp he).1
    simp [Pi.single_apply, he, Ne.symm he]
  · simp

theorem ambient_diagonal (P U W : Subgroup G) (hUP : U ≤ P) (hWP : W ⊓ P = ⊥)
    (ρ : Representation ℂ P V) (hρ : ∀ p : P, (p : G) ∈ U → ρ p = 1) (x : G) :
    (LinearMap.proj x).comp ((ambient P U W ρ).comp
      (LinearMap.single ℂ (fun _ : G => V) x)) =
      (Fintype.card P : ℂ)⁻¹ • (Fintype.card U : ℂ) • (1 : Module.End ℂ V) := by
  classical
  ext v
  change ambient P U W ρ (Pi.single x v) x =
    (Fintype.card P : ℂ)⁻¹ • ((Fintype.card U : ℂ) • v)
  rw [ambient_apply]
  simp only [diagonal_sum P U W hUP hWP ρ hρ, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

theorem trace_ambient [FiniteDimensional ℂ V]
    (P U W : Subgroup G) (hUP : U ≤ P) (hWP : W ⊓ P = ⊥)
    (ρ : Representation ℂ P V) (hρ : ∀ p : P, (p : G) ∈ U → ρ p = 1) :
    LinearMap.trace ℂ (G → V) (ambient P U W ρ) =
      (Nat.card G : ℂ) / (Nat.card P : ℂ) * (Nat.card U : ℂ) *
        (Module.finrank ℂ V : ℂ) := by
  classical
  rw [trace_finite_pi]
  simp_rw [ambient_diagonal P U W hUP hWP ρ hρ, map_smul, LinearMap.trace_one]
  simp only [smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, div_eq_mul_inv]
  ring

end Feit.FiniteFunctionRadicalTraceR12
