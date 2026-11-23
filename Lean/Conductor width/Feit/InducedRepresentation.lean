import Feit.Induction
import Mathlib.RepresentationTheory.Coinduced

/-!
# A finite induced representation and its ordinary character

The equivariant-function model is Mathlib's actual coinduced representation.
For finite groups its trace is the literal ordinary induction formula. The
trace calculation uses the averaging projector and finite coordinate blocks.
-/

noncomputable section

open scoped BigOperators

namespace Feit

attribute [local instance] Classical.propDecidable

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (H : Subgroup G) (ρ : Representation ℂ H V)

/-- The auxiliary left action whose fixed functions are equivariant functions. -/
def inductionLeftAction : Representation ℂ H (G → V) where
  toFun h :=
    { toFun := fun f x => ρ h (f ((h : G)⁻¹ * x))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  map_one' := by ext; simp
  map_mul' h k := by
    apply LinearMap.ext
    intro f
    funext x
    change ρ (h * k) (f (((h * k : H) : G)⁻¹ * x)) =
      ρ h (ρ k (f ((k : G)⁻¹ * ((h : G)⁻¹ * x))))
    simp [mul_assoc, Module.End.mul_apply]

omit [FiniteDimensional ℂ V] in
theorem inductionLeftAction_invariants :
    (inductionLeftAction H ρ).invariants = Representation.coindV H.subtype ρ := by
  ext f
  constructor
  · intro hf h x
    have hx := congrFun (hf h) ((h : G) * x)
    simpa [inductionLeftAction] using hx.symm
  · intro hf h
    ext x
    have hx := hf h ((h : G)⁻¹ * x)
    simpa [inductionLeftAction] using hx.symm

local instance inductionSubgroupFintype : Fintype H := Fintype.ofFinite H

local instance inductionCardInvertible : Invertible (Fintype.card H : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- The averaging projection onto equivariant functions. -/
def inductionProjection : (G → V) →ₗ[ℂ] Representation.coindV H.subtype ρ :=
  (inductionLeftAction H ρ).averageMap.codRestrict _ fun f => by
    rw [← inductionLeftAction_invariants]
    exact (inductionLeftAction H ρ).averageMap_invariant f

omit [FiniteDimensional ℂ V] in
theorem inductionProjection_apply (f : G → V) (x : G) :
    (inductionProjection H ρ f).val x =
      (Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ h (f ((h : G)⁻¹ * x)) := by
  simp [inductionProjection, Representation.averageMap, GroupAlgebra.average,
    map_sum, inductionLeftAction, invOf_eq_inv]

omit [FiniteDimensional ℂ V] in
theorem inductionProjection_subtype :
    (inductionProjection H ρ).comp (Representation.coindV H.subtype ρ).subtype = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact (inductionLeftAction H ρ).averageMap_id f.val
    (by rw [inductionLeftAction_invariants]; exact f.property)

/-- Trace on a finite product is the sum of the diagonal-block traces. -/
theorem trace_finite_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (ι → V)) :
    LinearMap.trace ℂ (ι → V) A =
      ∑ i : ι, LinearMap.trace ℂ V
        ((LinearMap.proj i).comp (A.comp (LinearMap.single ℂ (fun _ : ι => V) i))) := by
  classical
  have hs : (∑ i : ι, (LinearMap.single ℂ (fun _ : ι => V) i).comp
      (LinearMap.proj i)) = (1 : Module.End ℂ (ι → V)) := by
    ext f x
    simp
  calc
    _ = LinearMap.trace ℂ (ι → V) (A * ∑ i : ι,
        (LinearMap.single ℂ (fun _ : ι => V) i).comp (LinearMap.proj i)) := by
      rw [hs, mul_one]
    _ = _ := by
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change LinearMap.trace ℂ (ι → V)
        ((A.comp (LinearMap.single ℂ (fun _ : ι => V) i)).comp (LinearMap.proj i)) = _
      exact LinearMap.trace_comp_comm' _ _

/-- The ambient extension of one operator on equivariant functions. -/
def inductionAmbientOperator (g : G) : Module.End ℂ (G → V) :=
  (Representation.coindV H.subtype ρ).subtype.comp
    ((Representation.coind H.subtype ρ g).comp (inductionProjection H ρ))

theorem trace_inductionAmbientOperator (g : G) :
    LinearMap.trace ℂ (G → V) (inductionAmbientOperator H ρ g) =
      (Representation.coind H.subtype ρ).character g := by
  unfold inductionAmbientOperator Representation.character
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, inductionProjection_subtype]
  rfl

omit [FiniteDimensional ℂ V] in
theorem inductionAmbientOperator_apply (g x : G) (f : G → V) :
    inductionAmbientOperator H ρ g f x =
      (Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ h (f ((h : G)⁻¹ * (x * g))) :=
  inductionProjection_apply H ρ f (x * g)

omit [Fintype G] in
theorem induction_diagonal_condition (g x : G) (h : H) :
    (h : G)⁻¹ * (x * g) = x ↔ (h : G) = x * g * x⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, eq_comm]

omit [FiniteDimensional ℂ V] in
theorem inductionAmbientOperator_diagonal (g x : G) :
    (LinearMap.proj x).comp ((inductionAmbientOperator H ρ g).comp
      (LinearMap.single ℂ (fun _ : G => V) x)) =
    (Fintype.card H : ℂ)⁻¹ •
      ∑ h : H, if (h : G) = x * g * x⁻¹ then ρ h else 0 := by
  classical
  ext v
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
    inductionAmbientOperator_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : (h : G) = x * g * x⁻¹
  · have he := (induction_diagonal_condition H g x h).2 hh
    rw [he]
    simp only [Pi.single_eq_same, if_pos hh]
  · have he := mt (induction_diagonal_condition H g x h).1 hh
    simp [he, hh]

omit [FiniteDimensional ℂ V] in
theorem sum_induction_diagonal (g x : G) :
    (∑ h : H, if (h : G) = x * g * x⁻¹ then ρ.character h else 0) =
      inductionSummand H ρ.character g x⁻¹ := by
  classical
  unfold inductionSummand
  simp only [inv_inv]
  split_ifs with hx
  · rw [Finset.sum_eq_single (⟨x * g * x⁻¹, hx⟩ : H)]
    · simp
    · intro h _ hh
      have he : (h : G) ≠ x * g * x⁻¹ := fun he => hh (Subtype.ext he)
      simp [he]
    · simp
  · apply Finset.sum_eq_zero
    intro h _
    have he : (h : G) ≠ x * g * x⁻¹ := fun he => hx (he ▸ h.property)
    simp [he]

/-- The actual equivariant-function representation has the ordinary induced
character, with no realization or trace-formula assumption. -/
theorem coind_character_eq_inducedCharacterFunction :
    (Representation.coind H.subtype ρ).character =
      inducedCharacterFunction H ρ.character := by
  classical
  funext g
  rw [← trace_inductionAmbientOperator H ρ g, trace_finite_pi]
  simp_rw [inductionAmbientOperator_diagonal, map_smul, map_sum]
  simp only [smul_eq_mul]
  rw [← Finset.mul_sum]
  simp_rw [apply_ite (LinearMap.trace ℂ V), map_zero]
  change (Fintype.card H : ℂ)⁻¹ *
    (∑ x : G, ∑ h : H, if (h : G) = x * g * x⁻¹ then ρ.character h else 0) = _
  simp_rw [sum_induction_diagonal H ρ g]
  have hinv : (∑ x : G, inductionSummand H ρ.character g x⁻¹) =
      ∑ x : G, inductionSummand H ρ.character g x := by
    simpa using Function.Bijective.sum_comp (Equiv.inv G).bijective
      (inductionSummand H ρ.character g)
  rw [hinv]
  simp only [inducedCharacterFunction, Nat.card_eq_fintype_card]
  congr 1
  congr 1
  ext x
  simp

/-- The finite induced representation in its equivariant-function model. -/
abbrev finiteInducedRepresentation := Representation.coind H.subtype ρ

theorem finiteInducedRepresentation_character :
    (finiteInducedRepresentation H ρ).character =
      inducedCharacterFunction H ρ.character :=
  coind_character_eq_inducedCharacterFunction H ρ

end Feit
