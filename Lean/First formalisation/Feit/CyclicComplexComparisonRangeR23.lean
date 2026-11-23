import Feit.CyclicComplexGeneratorPowerR23
import Feit.RepresentationRangeBaseChangeR19

/-! The image of the existing comparison map is the actual compared
idempotent range. All maps and both idempotents are supplied and fixed;
the proof composes explicit equivalences without selecting new data. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CyclicComplexComparisonRangeR23

variable {K V V₀ W W₀ : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module K V₀]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W₀] [Module ℂ W₀]

theorem comparisonMap_range (e : Module.End K V₀) (he : IsIdempotentElem e)
    (f : Module.End ℂ W₀) (hf : IsIdempotentElem f)
    (c : ℂ ⊗[K] V₀ ≃ₗ[ℂ] W₀) (hmap : c.conj (e.baseChange ℂ) = f)
    (t : V ≃ₗ[K] LinearMap.range e) (eEta : W ≃ₗ[ℂ] ℂ ⊗[K] V) :
    LinearMap.range (CyclicComplexGeneratorPowerR23.comparisonMap
      ((LinearMap.range e).subtype.comp t.toLinearMap) eEta c) = LinearMap.range f := by
  let er : W ≃ₗ[ℂ] LinearMap.range f :=
    eEta.trans ((t.baseChange K ℂ V (LinearMap.range e)).trans
      (RepresentationRangeBaseChangeR19.rangeLinearEquiv e he f hf c hmap))
  have hv (z : ℂ ⊗[K] V) :
      (RepresentationRangeBaseChangeR19.rangeLinearEquiv e he f hf c hmap
        (t.baseChange K ℂ V (LinearMap.range e) z) : W₀) =
      c (((LinearMap.range e).subtype.comp t.toLinearMap).baseChange ℂ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hy
    | tmul a x => rfl
  have hvalue (x : W) :
      (er x : W₀) = CyclicComplexGeneratorPowerR23.comparisonMap
        ((LinearMap.range e).subtype.comp t.toLinearMap) eEta c x :=
    hv (eEta x)
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    rw [← hvalue x]
    exact (er x).property
  · intro y hy
    obtain ⟨x, hx⟩ := er.surjective ⟨y, hy⟩
    refine ⟨x, ?_⟩
    exact (hvalue x).symm.trans (congrArg Subtype.val hx)

end Feit.CyclicComplexComparisonRangeR23

