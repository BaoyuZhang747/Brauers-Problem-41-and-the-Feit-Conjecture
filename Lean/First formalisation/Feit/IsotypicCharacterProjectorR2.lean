import Feit.IsotypicEvaluation
import Feit.IsotypicCharacter
import Feit.CharacterTypes

/-!
# The actual ordinary-character isotypic projector

The operator is the literal character-weighted sum of the representation
operators. Its spectral action is derived from Schur's lemma and mathlib's
proved character orthogonality, rather than supplied as a projection premise.
This is the operator used in `selector_sample.tex`, Lemma `cla:projector`.
-/

noncomputable section

namespace Feit.IsotypicCharacterProjectorR2

open Representation
open scoped Classical

variable {G V W Z : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The action of the usual central character sum, with its literal
degree-over-group-order normalization. -/
def operator (η : Representation ℂ G V) (σ : Representation ℂ G W) :
    Module.End ℂ W :=
  (η.character 1 / (Nat.card G : ℂ)) •
    ∑ g : G, η.character g⁻¹ • σ g

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem operator_commutes (η : Representation ℂ G V) (σ : Representation ℂ G W)
    (h : G) : (operator η σ).comp (σ h) = (σ h).comp (operator η σ) := by
  classical
  unfold operator
  simp only [LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1
  simp only [← Module.End.mul_eq_comp, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul]
  refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ ?_
  intro g
  change η.character g⁻¹ • σ (g * h) =
    η.character (h⁻¹ * g * (h⁻¹)⁻¹)⁻¹ • σ (h * (h⁻¹ * g * (h⁻¹)⁻¹))
  simp only [mul_inv_rev, inv_inv]
  rw [← mul_assoc]
  have hc := η.char_conj g⁻¹ h⁻¹
  simp only [inv_inv] at hc
  rw [hc]
  congr 1
  congr 1
  group

/-- The weighted sum is a genuine group intertwiner. -/
def intertwiner (η : Representation ℂ G V) (σ : Representation ℂ G W) :
    IntertwiningMap σ σ :=
  ⟨operator η σ, operator_commutes η σ⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z] in
theorem operator_natural (η : Representation ℂ G V)
    (σ : Representation ℂ G W) (τ : Representation ℂ G Z)
    (f : IntertwiningMap σ τ) :
    (operator η τ).comp f.toLinearMap = f.toLinearMap.comp (operator η σ) := by
  classical
  unfold operator
  ext z
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun x => η.character g⁻¹ • x)
    (IntertwiningMap.isIntertwining σ τ f g z).symm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Trace of the actual weighted operator, before any irreducibility argument. -/
theorem trace_operator (η : Representation ℂ G V) (σ : Representation ℂ G W) :
    LinearMap.trace ℂ W (operator η σ) =
      η.character 1 * ((Nat.card G : ℂ)⁻¹ *
        ∑ g : G, σ.character g * η.character g⁻¹) := by
  classical
  simp only [operator, map_smul, map_sum, smul_eq_mul, Representation.character]
  simp only [div_eq_mul_inv, mul_assoc]
  congr 2
  exact Finset.sum_congr rfl (fun g _ => mul_comm _ _)

/-- On an irreducible representation the weighted sum is the identity precisely
on the prescribed irreducible type, and is zero on every other type. -/
theorem operator_on_irreducible (η : Representation ℂ G V)
    (σ : Representation ℂ G W) [IsIrreducible η] [IsIrreducible σ] :
    operator η σ = if Nonempty (Equiv η σ) then 1 else 0 := by
  classical
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨a, ha⟩ := Feit.scalar_linearMap_of_commutes σ (operator η σ)
    (operator_commutes η σ)
  have htrace := trace_operator η σ
  rw [ha, map_smul, LinearMap.trace_one, smul_eq_mul] at htrace
  have horth := Representation.char_orthonormal σ η
  rw [horth] at htrace
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) σ.asModule
  have : Nontrivial W := σ.asModuleEquiv.symm.nontrivial
  have hn : (Module.finrank ℂ W : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  split_ifs with h
  · obtain ⟨e⟩ := h
    have h : Nonempty (Equiv η σ) := ⟨e⟩
    have hd : η.character 1 = (Module.finrank ℂ W : ℂ) := by
      rw [Representation.char_iso e, Representation.char_one]
    simp only [h, ↓reduceIte, mul_one, hd] at htrace
    have ha1 : a = 1 := mul_right_cancel₀ hn (by simpa using htrace)
    rw [ha, ha1, one_smul]
  · simp only [h, ↓reduceIte, mul_zero] at htrace
    have ha0 : a = 0 := (mul_eq_zero.mp htrace).resolve_right hn
    rw [ha, ha0, zero_smul]

/-- The same literal operator on the actual group-algebra module. -/
def moduleOperator (η : Representation ℂ G V) (σ : Representation ℂ G W) :
    Module.End (MonoidAlgebra ℂ G) σ.asModule :=
  IntertwiningMap.equivLinearMapAsModule σ σ (intertwiner η σ)

set_option backward.isDefEq.respectTransparency false in
theorem moduleOperator_on_simple (η : Representation ℂ G V)
    (σ : Representation ℂ G W) [IsIrreducible η]
    (m : Submodule (MonoidAlgebra ℂ G) σ.asModule)
    [IsSimpleModule (MonoidAlgebra ℂ G) m] (x : m) :
    moduleOperator η σ x =
      if Nonempty (m ≃ₗ[MonoidAlgebra ℂ G] η.asModule) then x else 0 := by
  let τ := Representation.ofModule (k := ℂ) (G := G) m
  let f := submoduleIntertwiner σ m
  have hf : Function.Injective f := submoduleIntertwiner_injective σ m
  let : FiniteDimensional ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    Module.Finite.of_injective f.toLinearMap hf
  have : IsIrreducible τ :=
    (Representation.isSimpleModule_iff_irreducible_ofModule m).mp inferInstance
  have he : Nonempty (Equiv η τ) ↔
      Nonempty (m ≃ₗ[MonoidAlgebra ℂ G] η.asModule) := by
    constructor
    · rintro ⟨e⟩
      exact ⟨(ofModuleAsModuleEquiv (G := G) (M := m)).symm.trans
        (LinearEquiv.ofBijective
          (IntertwiningMap.equivLinearMapAsModule τ η e.symm.toIntertwiningMap)
          e.symm.bijective)⟩
    · rintro ⟨e⟩
      let e' := e.symm.trans (ofModuleAsModuleEquiv (G := G) (M := m)).symm
      let f' := (IntertwiningMap.equivLinearMapAsModule η τ).symm e'.toLinearMap
      exact ⟨f'.ofBijective e'.bijective⟩
  have hn := congrArg (fun T : _ →ₗ[ℂ] W =>
    T ((RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m).symm x))
    (operator_natural η τ σ f)
  rw [operator_on_irreducible η τ] at hn
  apply σ.asModuleEquiv.injective
  split_ifs with h
  · rw [if_pos (he.mpr h)] at hn
    exact hn
  · rw [if_neg (fun h' => h (he.mp h'))] at hn
    change operator η σ (σ.asModuleEquiv x) = σ.asModuleEquiv 0
    simpa [f, submoduleIntertwiner] using hn

/-- The weighted operator fixes the actual isotypic component pointwise. -/
theorem moduleOperator_eq_self_on_isotypic (η : Representation ℂ G V)
    (σ : Representation ℂ G W) [IsIrreducible η] :
    isotypicComponent (MonoidAlgebra ℂ G) σ.asModule η.asModule ≤
      LinearMap.eqLocus (moduleOperator η σ) 1 := by
  apply sSup_le
  rintro m ⟨e⟩ x hx
  have : IsSimpleModule (MonoidAlgebra ℂ G) m := IsSimpleModule.congr e
  change moduleOperator η σ x = x
  simpa only [if_pos (show Nonempty (m ≃ₗ[MonoidAlgebra ℂ G] η.asModule) from ⟨e⟩)]
    using moduleOperator_on_simple η σ m ⟨x, hx⟩

/-- Maschke's theorem and the irreducible spectral action identify the image
with the literal sum of all submodules of the prescribed irreducible type. -/
theorem range_moduleOperator (η : Representation ℂ G V)
    (σ : Representation ℂ G W) [IsIrreducible η] :
    LinearMap.range (moduleOperator η σ) =
      isotypicComponent (MonoidAlgebra ℂ G) σ.asModule η.asModule := by
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let C := isotypicComponent (MonoidAlgebra ℂ G) σ.asModule η.asModule
  have himage : (⊤ : Submodule (MonoidAlgebra ℂ G) σ.asModule) ≤
      C.comap (moduleOperator η σ) := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra ℂ G) σ.asModule]
    apply sSup_le
    intro m hm x hx
    have : IsSimpleModule (MonoidAlgebra ℂ G) m := hm
    change moduleOperator η σ x ∈ C
    have ht := moduleOperator_on_simple η σ m ⟨x, hx⟩
    by_cases h : Nonempty (m ≃ₗ[MonoidAlgebra ℂ G] η.asModule)
    · rw [if_pos h] at ht
      rw [ht]
      exact (le_sSup h : m ≤ isotypicComponent (MonoidAlgebra ℂ G)
        σ.asModule η.asModule) hx
    · rw [if_neg h] at ht
      rw [ht]
      exact C.zero_mem
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact himage (Submodule.mem_top : x ∈ (⊤ : Submodule (MonoidAlgebra ℂ G) σ.asModule))
  · intro x hx
    exact ⟨x, moduleOperator_eq_self_on_isotypic η σ hx⟩

/-- Idempotence is a conclusion about the explicit character sum. -/
theorem moduleOperator_idempotent (η : Representation ℂ G V)
    (σ : Representation ℂ G W) [IsIrreducible η] :
    (moduleOperator η σ).comp (moduleOperator η σ) = moduleOperator η σ := by
  ext x
  apply moduleOperator_eq_self_on_isotypic η σ
  rw [← range_moduleOperator η σ]
  exact ⟨x, rfl⟩

end Feit.IsotypicCharacterProjectorR2
