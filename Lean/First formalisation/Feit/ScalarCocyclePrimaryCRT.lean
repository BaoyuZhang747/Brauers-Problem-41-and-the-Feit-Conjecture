import Feit.ScalarCocycleCRT
import Mathlib.Data.ZMod.QuotientRing

/-! Joining every primary correction in the canonical cyclic-extension
argument. The CRT equivalence and its reduction maps are constructed from
the actual factorization of the modulus, including the trivial modulus 1. -/

noncomputable section
namespace Feit.ScalarCocycle

variable {Γ R : Type*} [CommGroup Γ] [CommRing R]

/-- Independent invertible displacements in each component determine one
unique scalar coboundary in the original ring. -/
theorem exists_unique_coboundary_of_pi {ι : Type*} {S : ι → Type*}
    [∀ i, CommRing (S i)] (e : R ≃+* ((i : ι) → S i))
    (u : Γ →* Rˣ) (a : Γ → R) (ha : IsCocycle u a)
    (hunit : ∀ i, ∃ δ : Γ, IsUnit (e (u δ : R) i - 1)) :
    ∃! c : R, ∀ σ, a σ = ((u σ : R) - 1) * c := by
  classical
  let φ (i : ι) : R →+* S i := (Pi.evalRingHom S i).comp e.toRingHom
  have hcomponent (i : ι) : ∃! c : S i,
      ∀ σ, φ i (a σ) = ((mapAction (φ i) u σ : S i) - 1) * c := by
    obtain ⟨δ, hδ⟩ := hunit i
    exact exists_unique_coboundary (mapAction (φ i) u) ((φ i) ∘ a)
      (map_isCocycle (φ i) u a ha) δ hδ
  choose c hc hu using hcomponent
  refine ⟨e.symm c, ?_, ?_⟩
  · intro σ
    apply e.injective
    funext i
    have h := hc i σ
    change e (a σ) i = (e (u σ : R) i - 1) * c i at h
    simpa only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply,
      Pi.one_apply, e.apply_symm_apply] using h
  · intro b hb
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    apply hu i
    intro σ
    change φ i (a σ) = (φ i (u σ : R) - 1) * φ i b
    simpa only [map_mul, map_sub, map_one] using congrArg (φ i) (hb σ)

/-- The literal projection to the primary factor indexed by a prime
divisor, rather than an independently chosen scalar action. -/
def primaryReduction (n : ℕ) (p : n.primeFactors) :
    ZMod n →+* ZMod ((p : ℕ) ^ n.factorization p) :=
  ZMod.castHom (Nat.ordProj_dvd n p) _

theorem equivPi_apply_eq_primaryReduction {n : ℕ} (hn : n ≠ 0)
    (x : ZMod n) (p : n.primeFactors) :
    ZMod.equivPi n hn x p = primaryReduction n p x := by
  exact RingHom.congr_fun
    (Subsingleton.elim
      ((Pi.evalRingHom (fun p : n.primeFactors =>
        ZMod ((p : ℕ) ^ n.factorization p)) p).comp (ZMod.equivPi n hn).toRingHom)
      (primaryReduction n p)) x

/-- A single correction is obtained over Z/m from the separately proved
primary unit conditions, with uniqueness over the whole quotient. -/
theorem exists_unique_coboundary_primary {n : ℕ} (hn : n ≠ 0)
    (u : Γ →* (ZMod n)ˣ) (a : Γ → ZMod n) (ha : IsCocycle u a)
    (hunit : ∀ p : n.primeFactors, ∃ δ : Γ,
      IsUnit (primaryReduction n p (u δ : ZMod n) - 1)) :
    ∃! c : ZMod n, ∀ σ, a σ = ((u σ : ZMod n) - 1) * c := by
  apply exists_unique_coboundary_of_pi (ZMod.equivPi n hn) u a ha
  intro p
  simpa only [equivPi_apply_eq_primaryReduction] using hunit p

end Feit.ScalarCocycle
