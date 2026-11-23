import Feit.FinitePlaceGaloisTransport

/-! Literal Kummer coefficient equations descend from a specified local
algebraic closure to the actual decomposition group. These are field-equation
transport lemmas, with no character or global-extension conclusion assumed. -/

noncomputable section
namespace Feit.FinitePlaceGalois.CompletionData

open NumberField IsDedekindDomain

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 E)}
  (D : CompletionData K E v w)
  (Ω : Type*) [Field Ω] [Algebra (v.adicCompletion K) Ω]
  [IsAlgClosure (v.adicCompletion K) Ω]

theorem kummer_return_iff
    (j : letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      D.completionMap.toAlgebra
      w.adicCompletion E →ₐ[v.adicCompletion K] Ω)
    (σ : decompositionGroup K E w) (x t : E) (k : ℤ) :
    D.liftTo Ω j σ (j (algebraMap E (w.adicCompletion E) x)) =
        j (algebraMap E (w.adicCompletion E) x) *
          (D.liftTo Ω j σ (j (algebraMap E (w.adicCompletion E) t)) /
            j (algebraMap E (w.adicCompletion E) t)) ^ k ↔
      σ.val x = x * (σ.val t / t) ^ k := by
  let : Algebra (v.adicCompletion K) (w.adicCompletion E) := D.completionMap.toAlgebra
  rw [D.liftTo_commutes, D.liftTo_commutes]
  let e : E →+* Ω := j.toRingHom.comp (algebraMap E (w.adicCompletion E))
  change e (σ.val x) = e x * (e (σ.val t) / e t) ^ k ↔ _
  rw [← map_div₀, ← map_zpow₀, ← map_mul]
  exact e.injective.eq_iff

/-- A single local solution yields simultaneous equations on the entire
actual decomposition group; its choice is allowed to depend on the place. -/
theorem exists_decomposition_returns
    (j : letI : Algebra (v.adicCompletion K) (w.adicCompletion E) :=
      D.completionMap.toAlgebra
      w.adicCompletion E →ₐ[v.adicCompletion K] Ω)
    {X Y : Type*} (f : X → Y → E) (t : E) (k : Y → ℤ)
    (hlocal : ∃ a : X, ∀ σ : Ω ≃ₐ[v.adicCompletion K] Ω, ∀ y : Y,
      σ (j (algebraMap E (w.adicCompletion E) (f a y))) =
        j (algebraMap E (w.adicCompletion E) (f a y)) *
          (σ (j (algebraMap E (w.adicCompletion E) t)) /
            j (algebraMap E (w.adicCompletion E) t)) ^ k y) :
    ∃ a : X, ∀ σ : decompositionGroup K E w, ∀ y : Y,
      σ.val (f a y) = f a y * (σ.val t / t) ^ k y := by
  obtain ⟨a, ha⟩ := hlocal
  exact ⟨a, fun σ y => (D.kummer_return_iff Ω j σ (f a y) t (k y)).mp
    (ha (D.liftTo Ω j σ) y)⟩

end Feit.FinitePlaceGalois.CompletionData
