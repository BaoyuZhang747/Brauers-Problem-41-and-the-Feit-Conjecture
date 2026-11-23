import Feit.RadicalSumAutomorphismCovarianceR12

/-! Composition and scalar laws of the actual coefficient/inverse-pullback
operator. An original coefficient factor law gives the SAME factor on functions;
no projective multiplication law for the function operators is supplied. -/
noncomputable section
namespace Feit.RadicalTransportCompositionR13
open RadicalSumAutomorphismCovarianceR12

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]

theorem transport_one :
    transport (1 : MulAut G) (1 : Module.End ℂ V) = 1 := by
  apply LinearMap.ext
  intro f
  funext x
  rfl

theorem transport_comp (a b : MulAut G) (q t : Module.End ℂ V) :
    (transport a q).comp (transport b t) = transport (a * b) (q.comp t) := by
  apply LinearMap.ext
  intro f
  funext x
  rfl

theorem transport_smul (a : MulAut G) (q : Module.End ℂ V) (c : ℂ) :
    transport a (c • q) = c • transport a q := by
  apply LinearMap.ext
  intro f
  funext x
  rfl

theorem family_one {H : Type*} [Group H]
    (a : H →* MulAut G) (q : H → Module.End ℂ V) (hq : q 1 = 1) :
    transport (a 1) (q 1) = 1 := by
  rw [map_one, hq]
  exact transport_one

theorem family_factor {H : Type*} [Group H]
    (a : H →* MulAut G) (q : H → Module.End ℂ V) (c : H → H → ℂ)
    (hq : ∀ h k, (q h).comp (q k) = c h k • q (h * k)) (h k : H) :
    (transport (a h) (q h)).comp (transport (a k) (q k)) =
      c h k • transport (a (h * k)) (q (h * k)) := by
  calc
    _ = transport (a h * a k) ((q h).comp (q k)) :=
      transport_comp (a h) (a k) (q h) (q k)
    _ = transport (a (h * k)) (c h k • q (h * k)) := by
      rw [map_mul, hq]
    _ = _ := transport_smul (a (h * k)) (q (h * k)) (c h k)

end Feit.RadicalTransportCompositionR13
