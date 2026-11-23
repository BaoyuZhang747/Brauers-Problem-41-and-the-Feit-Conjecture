import Feit.CyclicAutomorphismRepresentationR14

/-! Compare the actual automorphism-ambient representations on the original
normal group and its prescribed generator. A compatible coefficient return
uses exactly the original scalar function on the whole ambient group. -/

noncomputable section
namespace Feit.CyclicAmbientEquivalenceR14

open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (φ : MulAut G) (R : Representation K (Ambient φ) V)
  (T : Representation K (Ambient φ) W) (e : V ≃ₗ[K] W)
  (hN : ∀ g x, e (R (SemidirectProduct.inl g) x) = T (SemidirectProduct.inl g) (e x))
  (hgen : ∀ x, e (R (generatorElement φ) x) = T (generatorElement φ) (e x))

include hN hgen in
theorem intertwines (g : Ambient φ) (x : V) : e (R g x) = T g (e x) := by
  let f : Ambient φ →* (Module.End K W)ˣ :=
    (Units.map e.conjRingEquiv.toMonoidHom).comp R.asGroupHom
  have hf : f = T.asGroupHom := by
    apply CyclicQuotientActionExtension.hom_ext (normal φ) (generatorElement φ)
      (generator_spans_top φ)
    · apply MonoidHom.ext
      intro n
      obtain ⟨a, rfl⟩ := (normalEquiv φ).surjective n
      apply Units.ext
      apply LinearMap.ext
      intro y
      change e (R (SemidirectProduct.inl a) (e.symm y)) = T (SemidirectProduct.inl a) y
      rw [hN, e.apply_symm_apply]
    · apply Units.ext
      apply LinearMap.ext
      intro y
      change e (R (generatorElement φ) (e.symm y)) = T (generatorElement φ) y
      rw [hgen, e.apply_symm_apply]
  have hv := LinearMap.congr_fun (congrArg Units.val (DFunLike.congr_fun hf g)) (e x)
  change e (R g (e.symm (e x))) = T g (e x) at hv
  simpa only [e.symm_apply_apply] using hv

/-- The same given linear equivalence now intertwines the whole actual group. -/
def equiv : Representation.Equiv R T :=
  Representation.Equiv.mk e (by
    intro g
    apply LinearMap.ext
    exact intertwines φ R T e hN hgen g)

theorem equiv_apply (x : V) : equiv φ R T e hN hgen x = e x := rfl

/-- No new scalar or cochain is chosen when the original coefficient
operators are compatible with the same actual equivalence. -/
theorem same_return (q : Representation.Equiv R T) (σ : K →+* K)
    (S : V →ₛₗ[σ] V) (U : W →ₛₗ[σ] W) (c : Ambient φ → K)
    (hSU : ∀ x, q (S x) = U (q x))
    (hS : ∀ g x, S (R g x) = c g • R g (S x)) (g : Ambient φ) (y : W) :
    U (T g y) = c g • T g (U y) := by
  obtain ⟨x, rfl⟩ := q.surjective y
  have hq (a : Ambient φ) (z : V) : q (R a z) = T a (q z) :=
    LinearMap.congr_fun (q.isIntertwining' a) z
  calc
    U (T g (q x)) = U (q (R g x)) := congrArg U (hq g x).symm
    _ = q (S (R g x)) := (hSU (R g x)).symm
    _ = q (c g • R g (S x)) := congrArg q (hS g x)
    _ = c g • T g (U (q x)) := by rw [map_smul, hq, hSU]

end Feit.CyclicAmbientEquivalenceR14
