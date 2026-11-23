import Feit.CarterReducedOperatorWordsR17

/-! Unit multiples of an injectively indexed intertwiner basis remain
independent after forgetting the intertwining property. -/
noncomputable section
namespace Feit.IntertwiningBasisIndependenceR18
open Representation

variable {K G V W ι κ : Type*} [Field K] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem linearIndependent (ρ : Representation K G V) (σ : Representation K G W)
    (B : Module.Basis ι K (IntertwiningMap ρ σ))
    (idx : κ → ι) (hinj : Function.Injective idx) (c : κ → Kˣ)
    (f : κ → V →ₗ[K] W)
    (hf : ∀ i, f i = (c i : K) • (B (idx i)).toLinearMap) :
    LinearIndependent K f := by
  let L := IntertwiningMap.toLinearMapl (ρ := ρ) (σ := σ)
  have hL : LinearMap.ker L = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    change u = 0
    apply IntertwiningMap.ext
    change L u = 0 at hu
    exact hu
  have hli := (B.linearIndependent.comp idx hinj).map' L hL
  have hscaled := hli.units_smul c
  have heq : f = fun i => (c i : K) • (B (idx i)).toLinearMap := funext hf
  rw [heq]
  exact hscaled

end Feit.IntertwiningBasisIndependenceR18
