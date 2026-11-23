import Feit.E6ZeroRawNeutralUpperLangR55
import Mathlib.Algebra.Group.Subgroup.Finite

/-! The SAME B-Lang witness supplies the actual diagonal geometry.
No arbitrary complement, order-three assumption or faithful-centre
separation is used. The graph inversion is kept separate from field power.
S, quotient periods, normal character and cover interpretation remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSameBDiagonalR55

variable {N Z Q : Type*} [Group N] [Group Z] [Group Q]

/-- Membership of both produced elements follows in the SAME F-stable B. -/
theorem same_B_memberships (F : Z →* Z) (i : N →* Z) (B : Subgroup Z)
    (hFB : ∀ z ∈ B, F z ∈ B) (a0 a g : N) (b : Z)
    (ha0 : i a0 ∈ B) (hb : b ∈ B)
    (ha : i a = b * i a0 * b⁻¹) (hg : i g = LangNormCarrier.lift F b) :
    i a ∈ B ∧ i g ∈ B := by
  constructor
  · rw [ha]
    exact B.mul_mem (B.mul_mem hb ha0) (B.inv_mem hb)
  · rw [hg, LangNormCarrier.lift]
    exact B.mul_mem hb (B.inv_mem (hFB b hb))

/-- The whole cyclic subgroup centralizes the actual diagonal factor. -/
theorem cyclic_commutes_diagonal (i : N →* Z) (hi : Function.Injective i)
    (B : Subgroup Z) (Delta : Subgroup N) (a : N) (haB : i a ∈ B)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d)) :
    ∀ l : Subgroup.zpowers a, ∀ d : Delta, Commute (l : N) (d : N) := by
  have hle : Subgroup.zpowers a ≤ B.comap i := Subgroup.zpowers_le.mpr haB
  intro l d
  exact Commute.of_map hi (hcentral (i l) (hle l.property) d d.property)

/-- Actual point intersection, followed through the same injective i. -/
theorem cyclic_disjoint_diagonal (i : N →* Z) (hi : Function.Injective i)
    (B : Subgroup Z) (Delta : Subgroup N) (a : N) (haB : i a ∈ B)
    (hinter : B ⊓ Delta.map i = ⊥) : Subgroup.zpowers a ⊓ Delta = ⊥ := by
  have hle : Subgroup.zpowers a ≤ B.comap i := Subgroup.zpowers_le.mpr haB
  apply le_antisymm ?_ bot_le
  intro x hx
  have hix : i x ∈ B ⊓ Delta.map i := ⟨hle hx.1, Subgroup.mem_map.mpr ⟨x,hx.2,rfl⟩⟩
  have he : i x = 1 := Subgroup.mem_bot.mp (hinter ▸ hix)
  exact Subgroup.mem_bot.mpr (hi (he.trans (map_one i).symm))

/-- SAME g in B centralizes Delta, so the retained R38 formula applies. -/
theorem same_lift_diagonal_conjugation
    (action : Q →* MulAut N) (i : N →* Z) (hi : Function.Injective i)
    (B : Subgroup Z) (Delta : Subgroup N) (g : N) (hgB : i g ∈ B)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (phi : Q) (p : ℕ) (hfield : ∀ d ∈ Delta, action phi d = d ^ p) :
    ∀ d ∈ Delta, (⟨g,phi⟩ : N ⋊[action] Q) * SemidirectProduct.inl d *
      (⟨g,phi⟩ : N ⋊[action] Q)⁻¹ = SemidirectProduct.inl (d ^ p) := by
  intro d hd
  exact E6OriginalCarrierGeometryR38.diagonal_conjugation action g d phi p
    (hfield d hd) (Commute.of_map hi (hcentral (i g) hgB d hd))

/-- Finite subgroup normalization follows from the actual field power. -/
theorem same_lift_normalizes_diagonal [Finite N] [Finite Q]
    (action : Q →* MulAut N) (i : N →* Z) (hi : Function.Injective i)
    (B : Subgroup Z) (Delta : Subgroup N) (g : N) (hgB : i g ∈ B)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (phi : Q) (p : ℕ) (hfield : ∀ d ∈ Delta, action phi d = d ^ p) :
    (⟨g,phi⟩ : N ⋊[action] Q) ∈ Subgroup.normalizer
      ((Delta.map SemidirectProduct.inl : Subgroup (N ⋊[action] Q)) : Set (N ⋊[action] Q)) := by
  apply Subgroup.mem_normalizer_fintype
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Subgroup.mem_map.mp hx
  rw [same_lift_diagonal_conjugation action i hi B Delta g hgB hcentral phi p hfield d hd]
  exact Subgroup.mem_map.mpr ⟨d ^ p,Delta.pow_mem hd p,rfl⟩

/-- Graph inversion is a separate literal action on the same Delta. -/
theorem graph_normalizes_diagonal [Finite N] [Finite Q] (action : Q →* MulAut N)
    (Delta : Subgroup N) (gamma : Q)
    (hgraph : ∀ d ∈ Delta, action gamma d = d⁻¹) :
    (SemidirectProduct.inr gamma : N ⋊[action] Q) ∈ Subgroup.normalizer
      ((Delta.map SemidirectProduct.inl : Subgroup (N ⋊[action] Q)) : Set (N ⋊[action] Q)) := by
  apply Subgroup.mem_normalizer_fintype
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Subgroup.mem_map.mp hx
  rw [← map_inv, ← SemidirectProduct.inl_aut, hgraph d hd]
  exact Subgroup.mem_map.mpr ⟨d⁻¹,Delta.inv_mem hd,rfl⟩

/-- Feed precisely the SAME raw construction's a/g/b into the ambient
diagonal conditions consumed by the lower-line caller. -/
theorem same_B_ambient_diagonal_data [Finite N] [Finite Q]
    (F : Z →* Z) (action : Q →* MulAut N)
    (i : N →* Z) (hi : Function.Injective i) (B : Subgroup Z)
    (hFB : ∀ z ∈ B, F z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (a0 a g : N) (b : Z) (ha0 : i a0 ∈ B) (hb : b ∈ B)
    (ha : i a = b * i a0 * b⁻¹) (hg : i g = LangNormCarrier.lift F b)
    (phi gamma : Q) (p : ℕ)
    (hfield : ∀ d ∈ Delta, action phi d = d ^ p)
    (hgraph : ∀ d ∈ Delta, action gamma d = d⁻¹) :
    (∀ l : E6ZeroAmbientCyclicLineR55.lower action a,
      ∀ d : (Delta.map SemidirectProduct.inl : Subgroup (N ⋊[action] Q)),
      Commute (l : N ⋊[action] Q) (d : N ⋊[action] Q)) ∧
    E6ZeroAmbientCyclicLineR55.lower action a ⊓ Delta.map SemidirectProduct.inl = ⊥ ∧
    (⟨g,phi⟩ : N ⋊[action] Q) ∈ Subgroup.normalizer
      ((Delta.map SemidirectProduct.inl : Subgroup (N ⋊[action] Q)) : Set (N ⋊[action] Q)) ∧
    (SemidirectProduct.inr gamma : N ⋊[action] Q) ∈ Subgroup.normalizer
      ((Delta.map SemidirectProduct.inl : Subgroup (N ⋊[action] Q)) : Set (N ⋊[action] Q)) := by
  obtain ⟨haB,hgB⟩ := same_B_memberships F i B hFB a0 a g b ha0 hb ha hg
  have hc := cyclic_commutes_diagonal i hi B Delta a haB hcentral
  have hd := cyclic_disjoint_diagonal i hi B Delta a haB hinter
  refine ⟨?_,?_,same_lift_normalizes_diagonal action i hi B Delta g hgB hcentral phi p hfield,
    graph_normalizes_diagonal action Delta gamma hgraph⟩
  · intro l d
    obtain ⟨l0,hl,hel⟩ := Subgroup.mem_map.mp l.property
    obtain ⟨d0,hd0,hed⟩ := Subgroup.mem_map.mp d.property
    rw [← hel,← hed]
    exact (hc ⟨l0,hl⟩ ⟨d0,hd0⟩).map SemidirectProduct.inl
  · change (Subgroup.zpowers a).map (SemidirectProduct.inl : N →* N ⋊[action] Q) ⊓
      Delta.map SemidirectProduct.inl = ⊥
    rw [← Subgroup.map_inf _ _ _ SemidirectProduct.inl_injective, hd, Subgroup.map_bot]

end Feit.E6ZeroSameBDiagonalR55
