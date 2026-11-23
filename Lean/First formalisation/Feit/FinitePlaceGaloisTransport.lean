import Feit.FinitePlaceGalois

/-! Transport to a chosen local algebraic closure and compatible embedding.
The finite-completion embedding is retained in every coefficient equation.
Individual extensions are supplied by Mathlib, with no section hypothesis. -/

noncomputable section
namespace Feit.FinitePlaceGalois.CompletionData

open NumberField IsDedekindDomain

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 E)}
  (D : CompletionData K E v w)
  (Ω : Type*) [Field Ω] [Algebra (v.adicCompletion K) Ω]
  [IsAlgClosure (v.adicCompletion K) Ω]

def liftTo
    (j : letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      D.completionMap.toAlgebra
      w.adicCompletion E →ₐ[v.adicCompletion K] Ω)
    (σ : decompositionGroup K E w) : Ω ≃ₐ[v.adicCompletion K] Ω := by
  letI : Algebra (v.adicCompletion K) (w.adicCompletion E) := D.completionMap.toAlgebra
  letI : Algebra (w.adicCompletion E) Ω := j.toRingHom.toAlgebra
  letI : IsScalarTower (v.adicCompletion K) (w.adicCompletion E) Ω :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  exact (D.equiv σ).liftNormal Ω

theorem liftTo_commutes
    (j : letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      D.completionMap.toAlgebra
      w.adicCompletion E →ₐ[v.adicCompletion K] Ω)
    (σ : decompositionGroup K E w) (x : E) :
    D.liftTo Ω j σ (j (algebraMap E (w.adicCompletion E) x)) =
      j (algebraMap E (w.adicCompletion E) (σ.val x)) := by
  let : Algebra (v.adicCompletion K) (w.adicCompletion E) := D.completionMap.toAlgebra
  let : Algebra (w.adicCompletion E) Ω := j.toRingHom.toAlgebra
  let : IsScalarTower (v.adicCompletion K) (w.adicCompletion E) Ω :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  change (D.equiv σ).liftNormal Ω (algebraMap (w.adicCompletion E) Ω
    (algebraMap E (w.adicCompletion E) x)) = _
  rw [AlgEquiv.liftNormal_commutes, D.commutes]
  rfl

theorem liftTo_eq_iff
    (j : letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      D.completionMap.toAlgebra
      w.adicCompletion E →ₐ[v.adicCompletion K] Ω)
    (σ : decompositionGroup K E w) (x y : E) :
    D.liftTo Ω j σ (j (algebraMap E (w.adicCompletion E) x)) =
      j (algebraMap E (w.adicCompletion E) y) ↔ σ.val x = y := by
  rw [D.liftTo_commutes]
  exact (j.injective.comp (algebraMap E (w.adicCompletion E)).injective).eq_iff

end Feit.FinitePlaceGalois.CompletionData
