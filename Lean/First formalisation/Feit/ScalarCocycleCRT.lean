import Feit.ScalarCocycle
import Mathlib.Data.ZMod.Basic

/-!
# Joining scalar cocycle constants by the Chinese remainder theorem

This is the actual ring-product/CRT gluing step in
`exc:canonical-cyclic-extension`. The two primary factors may use different
Galois elements to obtain invertible displacements. A single constant in
the original ring is constructed, before quantifying over the acting group.
The character-extension torsor and the existence of these displacement
elements are not asserted by this calculation.
-/

namespace Feit.ScalarCocycle

variable {Γ R S T : Type*} [CommGroup Γ] [CommRing R] [CommRing S] [CommRing T]

def mapAction (φ : R →+* S) (u : Γ →* Rˣ) : Γ →* Sˣ :=
  (Units.map φ.toMonoidHom).comp u

@[simp] theorem mapAction_coe (φ : R →+* S) (u : Γ →* Rˣ) (σ : Γ) :
    (mapAction φ u σ : S) = φ (u σ : R) := rfl

theorem map_isCocycle (φ : R →+* S) (u : Γ →* Rˣ)
    (a : Γ → R) (ha : IsCocycle u a) :
    IsCocycle (mapAction φ u) (φ ∘ a) := by
  intro σ τ
  change φ (a (σ * τ)) = φ (a σ) + φ (u σ : R) * φ (a τ)
  rw [ha, map_add, map_mul]

/-- An actual ring-product equivalence joins constants obtained from
possibly different unit displacements in the two factors. -/
theorem exists_unique_coboundary_of_product
    (e : R ≃+* S × T) (u : Γ →* Rˣ) (a : Γ → R) (ha : IsCocycle u a)
    (δS δT : Γ)
    (hS : IsUnit ((e (u δS : R)).1 - 1))
    (hT : IsUnit ((e (u δT : R)).2 - 1)) :
    ∃! c : R, ∀ σ, a σ = ((u σ : R) - 1) * c := by
  let φ : R →+* S := (RingHom.fst S T).comp e.toRingHom
  let ψ : R →+* T := (RingHom.snd S T).comp e.toRingHom
  obtain ⟨cS, hcS, huS⟩ := exists_unique_coboundary
    (mapAction φ u) (φ ∘ a) (map_isCocycle φ u a ha) δS hS
  obtain ⟨cT, hcT, huT⟩ := exists_unique_coboundary
    (mapAction ψ u) (ψ ∘ a) (map_isCocycle ψ u a ha) δT hT
  refine ⟨e.symm (cS, cT), ?_, ?_⟩
  · intro σ
    apply e.injective
    apply Prod.ext
    · change (e (a σ)).1 = (e (((u σ : R) - 1) * e.symm (cS, cT))).1
      have h := hcS σ
      change (e (a σ)).1 = ((e (u σ : R)).1 - 1) * cS at h
      simpa only [map_mul, map_sub, map_one, Prod.fst_mul, Prod.fst_sub,
        Prod.fst_one, e.apply_symm_apply] using h
    · change (e (a σ)).2 = (e (((u σ : R) - 1) * e.symm (cS, cT))).2
      have h := hcT σ
      change (e (a σ)).2 = ((e (u σ : R)).2 - 1) * cT at h
      simpa only [map_mul, map_sub, map_one, Prod.snd_mul, Prod.snd_sub,
        Prod.snd_one, e.apply_symm_apply] using h
  · intro b hb
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · apply huS
      intro σ
      change φ (a σ) = (φ (u σ : R) - 1) * φ b
      simpa only [map_mul, map_sub, map_one] using congrArg φ (hb σ)
    · apply huT
      intro σ
      change ψ (a σ) = (ψ (u σ : R) - 1) * ψ b
      simpa only [map_mul, map_sub, map_one] using congrArg ψ (hb σ)

/-- Literal CRT over Z/(mn), with independent primary displacement
elements. No field structure or division by a nonunit is used. -/
theorem exists_unique_coboundary_chineseRemainder {m n : ℕ} (hmn : m.Coprime n)
    (u : Γ →* (ZMod (m * n))ˣ) (a : Γ → ZMod (m * n)) (ha : IsCocycle u a)
    (δm δn : Γ)
    (hm : IsUnit ((ZMod.chineseRemainder hmn (u δm : ZMod (m * n))).1 - 1))
    (hn : IsUnit ((ZMod.chineseRemainder hmn (u δn : ZMod (m * n))).2 - 1)) :
    ∃! c : ZMod (m * n), ∀ σ, a σ = ((u σ : ZMod (m * n)) - 1) * c :=
  exists_unique_coboundary_of_product (ZMod.chineseRemainder hmn) u a ha δm δn hm hn

end Feit.ScalarCocycle
