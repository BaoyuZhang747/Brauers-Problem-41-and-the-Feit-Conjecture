import Feit.TwoConstituentDecompositionR16

/-! The two spectral scalars of an actual commuting operator are derived
from the two irreducible constituents. The trace identity uses the same
constructed product equivalence and the original operator. -/
noncomputable section
open scoped Classical
namespace Feit.TwoConstituentSpectrumR16
open Representation TwoConstituentDecompositionR16

variable {G V W Z : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
  (τ : Representation ℂ G Z) [IsIrreducible σ] [IsIrreducible τ]

theorem scalar_on_embedding (hne : σ.character ≠ τ.character)
    (hchar : ρ.character = fun g => σ.character g + τ.character g)
    (f : IntertwiningMap σ ρ) (hf : f ≠ 0) (A : IntertwiningMap ρ ρ) :
    ∃ c : ℂ, ∀ w, A (f w) = c • f w := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (hom_finrank ρ σ τ hne hchar) hf (A.comp f)
  refine ⟨c, fun w => ?_⟩
  exact (congrArg (fun F : IntertwiningMap σ ρ => F w) hc).symm

theorem exists_spectral_scalars (hne : σ.character ≠ τ.character)
    (hchar : ρ.character = fun g => σ.character g + τ.character g)
    (A : IntertwiningMap ρ ρ) :
    ∃ (E : Equiv (σ.prod τ) ρ) (a b : ℂ),
      (∀ w z, A (E (w, z)) = E (a • w, b • z)) ∧
      LinearMap.trace ℂ V A.toLinearMap =
        a * (Module.finrank ℂ W : ℂ) + b * (Module.finrank ℂ Z : ℂ) := by
  obtain ⟨E⟩ := nonempty_product_equiv ρ σ τ hne hchar
  letI : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) σ.asModule
  letI : Nontrivial W := σ.asModuleEquiv.symm.nontrivial
  letI : Nontrivial τ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) τ.asModule
  letI : Nontrivial Z := τ.asModuleEquiv.symm.nontrivial
  let f : IntertwiningMap σ ρ := E.toIntertwiningMap.comp (IntertwiningMap.inl ℂ σ τ)
  let g : IntertwiningMap τ ρ := E.toIntertwiningMap.comp (IntertwiningMap.inr ℂ σ τ)
  have hfi : Function.Injective f := by
    intro x y h
    exact congrArg Prod.fst (E.injective h)
  have hgi : Function.Injective g := by
    intro x y h
    exact congrArg Prod.snd (E.injective h)
  have hf : f ≠ 0 := by
    intro h
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact hw (hfi (by simp only [h, IntertwiningMap.coe_zero, Pi.zero_apply]))
  have hg : g ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := exists_ne (0 : Z)
    exact hz (hgi (by simp only [h, IntertwiningMap.coe_zero, Pi.zero_apply]))
  obtain ⟨a, ha⟩ := scalar_on_embedding ρ σ τ hne hchar f hf A
  have hcτ : ρ.character = fun x => τ.character x + σ.character x := by
    simpa only [add_comm] using hchar
  obtain ⟨b, hb⟩ := scalar_on_embedding ρ τ σ (Ne.symm hne) hcτ g hg A
  have he (w : W) (z : Z) : E (w, z) = f w + g z := by
    change E (w, z) = E (w, 0) + E (0, z)
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hvalue (w : W) (z : Z) : A (E (w, z)) = E (a • w, b • z) := by
    rw [he, map_add, ha, hb]
    change a • E (w, 0) + b • E (0, z) = E (a • w, b • z)
    rw [← map_smul, ← map_smul, ← map_add]
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  let D : Module.End ℂ (W × Z) :=
    (a • (1 : Module.End ℂ W)).prodMap (b • (1 : Module.End ℂ Z))
  have hconj : E.toLinearEquiv.conj D = A.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := E.surjective v
    change E (D (E.symm (E x))) = A (E x)
    rw [Representation.Equiv.symm_apply_apply E x]
    exact (hvalue x.1 x.2).symm
  refine ⟨E, a, b, hvalue, ?_⟩
  rw [← hconj, LinearMap.trace_conj']
  change LinearMap.trace ℂ (W × Z)
    ((a • (1 : Module.End ℂ W)).prodMap (b • (1 : Module.End ℂ Z))) = _
  rw [LinearMap.trace_prodMap', map_smul, map_smul, LinearMap.trace_one,
    LinearMap.trace_one]
  rfl

end Feit.TwoConstituentSpectrumR16
