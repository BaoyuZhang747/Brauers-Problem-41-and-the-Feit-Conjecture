import Feit.CoefficientBasisTraceR13

/-! Character transport between distinct carriers uses the given semilinear
equivalence. Only its source coordinates are chosen inside the trace proof;
neither a target representation nor an equivalence witness is selected. -/

noncomputable section
namespace Feit.SemilinearCharacterTransportR22

local instance {K : Type*} [Field K] (σ : K ≃+* K) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance {K : Type*} [Field K] (σ : K ≃+* K) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V]

/-- The existing coefficient trace calculation holds for an arbitrary target carrier. -/
theorem trace_conjugate (σ : K ≃+* K) (E : V ≃ₛₗ[σ.toRingHom] W)
    (A : Module.End K V) :
    LinearMap.trace K W (E.conjRingEquiv A) = σ (LinearMap.trace K V A) := by
  classical
  let e := (Module.finBasis K V).equivFun
  let S : (Fin (Module.finrank K V) → K) ≃ₛₗ[σ.toRingHom]
      (Fin (Module.finrank K V) → K) := coordinateSemilinear σ
  let f : (Fin (Module.finrank K V) → K) ≃ₗ[K] W :=
    S.symm.trans (e.symm.trans E)
  let N := LinearMap.toMatrix' (e.conj A)
  let B := Matrix.toLin' (N.map σ.toRingHom)
  have hf (v : Fin (Module.finrank K V) → K) : f (S v) = E (e.symm v) := by
    change E (e.symm (S.symm (S v))) = _
    rw [S.symm_apply_apply]
  have hB (v : Fin (Module.finrank K V) → K) : B (S v) = S (e.conj A v) := by
    funext i
    change ((N.map σ.toRingHom).mulVec (σ.toRingHom ∘ v)) i = σ (e.conj A v i)
    exact (RingHom.map_mulVec σ.toRingHom N v i).symm.trans
      (congrArg σ (congrFun (LinearMap.toMatrix'_mulVec (e.conj A) v) i))
  have hconj : f.conj B = E.conjRingEquiv A := by
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := (S.trans f).surjective y
    change f (B (f.symm (f (S v)))) = E (A (E.symm (f (S v))))
    rw [f.symm_apply_apply, hB, hf, hf, E.symm_apply_apply]
    change E (e.symm (e (A (e.symm v)))) = E (A (e.symm v))
    rw [e.symm_apply_apply]
  rw [← hconj, LinearMap.trace_conj']
  change LinearMap.trace K _ (Matrix.toLin' (N.map σ.toRingHom)) = _
  rw [Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace]
  apply congrArg σ
  exact CoefficientBasisTraceR13.matrix_trace e A

/-- An actual cross-carrier intertwiner determines the target trace. -/
theorem trace_transport (σ : K ≃+* K) (E : V ≃ₛₗ[σ.toRingHom] W)
    (A : Module.End K V) (B : Module.End K W)
    (hE : ∀ x, E (A x) = B (E x)) :
    LinearMap.trace K W B = σ (LinearMap.trace K V A) := by
  have hB : E.conjRingEquiv A = B := by
    apply LinearMap.ext
    intro y
    change E (A (E.symm y)) = B y
    exact (hE (E.symm y)).trans (congrArg B (E.apply_symm_apply y))
  rw [← hB]
  exact trace_conjugate σ E A

/-- This applies directly to the constructed target range extension. -/
theorem character_conjugate {L : Type*} [Monoid L]
    (σ : K ≃+* K) (E : V ≃ₛₗ[σ.toRingHom] W)
    (R : Representation K L V) (a : L) :
    Representation.character (E.conjRingEquiv.toMonoidHom.comp R) a = σ (R.character a) :=
  trace_conjugate σ E (R a)

theorem character_transport {L : Type*} [Monoid L]
    (R : Representation K L V) (T : Representation K L W)
    (σ : K ≃+* K) (E : V ≃ₛₗ[σ.toRingHom] W)
    (hE : ∀ a x, E (R a x) = T a (E x)) (a : L) :
    T.character a = σ (R.character a) :=
  trace_transport σ E (R a) (T a) (hE a)

end Feit.SemilinearCharacterTransportR22
