import Feit.ScalarCocyclePointwise
import Feit.ScalarCocyclePrimaryCRT

/-! Exact CRT assembly for the pointwise-trivial cyclic-cocycle lemma. -/

noncomputable section
namespace Feit.ScalarCocycle

variable {Γ R S : Type*} [CommGroup Γ] [CommRing R] [CommRing S]

theorem map_isPointwiseCoboundary (φ : R →+* S) (u : Γ →* Rˣ)
    (a : Γ → R) (hp : IsPointwiseCoboundary u a) :
    IsPointwiseCoboundary (mapAction φ u) (φ ∘ a) := by
  intro σ
  obtain ⟨c, hc⟩ := hp σ
  refine ⟨φ c, ?_⟩
  change φ (a σ) = (φ (u σ : R) - 1) * φ c
  rw [hc, map_mul, map_sub, map_one]

theorem isCoboundary_of_pi {ι : Type*} {S : ι → Type*}
    [∀ i, CommRing (S i)] (e : R ≃+* ((i : ι) → S i))
    (u : Γ →* Rˣ) (a : Γ → R)
    (h : ∀ i, IsCoboundary
      (mapAction ((Pi.evalRingHom S i).comp e.toRingHom) u)
      (((Pi.evalRingHom S i).comp e.toRingHom) ∘ a)) :
    IsCoboundary u a := by
  choose c hc using h
  refine ⟨e.symm c, fun σ => ?_⟩
  apply e.injective
  funext i
  have hi := hc i σ
  change e (a σ) i = (e (u σ : R) i - 1) * c i at hi
  simpa only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply,
    Pi.one_apply, e.apply_symm_apply] using hi

theorem isCoboundary_of_primary {n : ℕ} (hn : n ≠ 0)
    (u : Γ →* (ZMod n)ˣ) (a : Γ → ZMod n)
    (h : ∀ p : n.primeFactors,
      IsCoboundary (mapAction (primaryReduction n p) u) ((primaryReduction n p) ∘ a)) :
    IsCoboundary u a := by
  apply isCoboundary_of_pi (ZMod.equivPi n hn) u a
  intro p
  have he : (Pi.evalRingHom (fun q : n.primeFactors =>
      ZMod ((q : ℕ) ^ n.factorization q)) p).comp (ZMod.equivPi n hn).toRingHom =
      primaryReduction n p := Subsingleton.elim _ _
  simpa only [he] using h p

theorem twice_isCoboundary_of_isCoboundary (u : Γ →* Rˣ) (a : Γ → R)
    (h : IsCoboundary u a) : IsCoboundary u (fun σ => 2 * a σ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨2 * c, fun σ => ?_⟩
  change 2 * a σ = ((u σ : R) - 1) * (2 * c)
  rw [hc σ]
  ring

theorem twice_isCoboundary_of_primary {n : ℕ} (hn : n ≠ 0)
    (u : Γ →* (ZMod n)ˣ) (a : Γ → ZMod n)
    (h : ∀ p : n.primeFactors,
      IsCoboundary (mapAction (primaryReduction n p) u)
        (fun σ => 2 * primaryReduction n p (a σ))) :
    IsCoboundary u (fun σ => 2 * a σ) := by
  apply isCoboundary_of_primary hn u (fun σ => 2 * a σ)
  intro p
  simpa only [Function.comp_def, map_mul, map_ofNat] using h p

end Feit.ScalarCocycle
