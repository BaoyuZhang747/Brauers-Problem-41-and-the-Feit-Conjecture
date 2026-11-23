import Feit.E6ZeroSameBDiagonalR55
import Feit.CyclicAutomorphismAmbient

/-! The actual oriented e acts on Delta by field power or field power
followed by inversion. Use the SAME B, b, x and g from Lang; no graph
automorphism is inserted into the cyclic stabilizer. The point intersection
and centralizing geometry are explicit original model inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedSameBDiagonalR57
open CyclicAutomorphismAmbient

/-- The same B witnesses derive all three diagonal conditions needed by
the original lower-line caller, for either actual signed field action. -/
theorem same_B_diagonal_data
    {N Z : Type} [Group N] [Finite N] [Group Z]
    (phi : MulAut N) (E : Z →* Z) (i : N →* Z) (hi : Function.Injective i)
    (B : Subgroup Z) (hEB : ∀ z ∈ B, E z ∈ B)
    (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (a0 x g : N) (b : Z) (ha0 : i a0 ∈ B) (hb : b ∈ B)
    (hx : i x = b * i a0 * b⁻¹) (hg : i g = LangNormCarrier.lift E b)
    (p : ℕ) (hfield : ∀ d ∈ Delta, phi d = d ^ p ∨ phi d = (d ^ p)⁻¹) :
    (∀ l : E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x,
      ∀ d : (Delta.map SemidirectProduct.inl : Subgroup (Ambient phi)),
      Commute (l : Ambient phi) (d : Ambient phi)) ∧
    E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x ⊓
      Delta.map SemidirectProduct.inl = ⊥ ∧
    (⟨g,generatorAut phi⟩ : Ambient phi) ∈ Subgroup.normalizer
      ((Delta.map SemidirectProduct.inl : Subgroup (Ambient phi)) : Set (Ambient phi)) := by
  obtain ⟨hxB,hgB⟩ := E6ZeroSameBDiagonalR55.same_B_memberships E i B hEB
    a0 x g b ha0 hb hx hg
  have hc := E6ZeroSameBDiagonalR55.cyclic_commutes_diagonal i hi B Delta x hxB hcentral
  have hd := E6ZeroSameBDiagonalR55.cyclic_disjoint_diagonal i hi B Delta x hxB hinter
  refine ⟨?_,?_,?_⟩
  · intro l d
    obtain ⟨l0,hl,hel⟩ := Subgroup.mem_map.mp l.property
    obtain ⟨d0,hd0,hed⟩ := Subgroup.mem_map.mp d.property
    rw [← hel,← hed]
    exact (hc ⟨l0,hl⟩ ⟨d0,hd0⟩).map SemidirectProduct.inl
  · change (Subgroup.zpowers x).map (SemidirectProduct.inl : N →* Ambient phi) ⊓
      Delta.map SemidirectProduct.inl = ⊥
    rw [← Subgroup.map_inf _ _ _ SemidirectProduct.inl_injective,hd,Subgroup.map_bot]
  · apply Subgroup.mem_normalizer_fintype
    intro y hy
    obtain ⟨d,hd0,rfl⟩ := Subgroup.mem_map.mp hy
    have hpd : phi d ∈ Delta := by
      rcases hfield d hd0 with hp | hp
      · rw [hp]
        exact Delta.pow_mem hd0 p
      · rw [hp]
        exact Delta.inv_mem (Delta.pow_mem hd0 p)
    have hgc : Commute g (phi d) :=
      Commute.of_map hi (hcentral (i g) hgB (phi d) hpd)
    have he : (⟨g,generatorAut phi⟩ : Ambient phi) * SemidirectProduct.inl d =
        SemidirectProduct.inl (phi d) * (⟨g,generatorAut phi⟩ : Ambient phi) := by
      apply SemidirectProduct.ext
      · change g * phi d = phi d * (Subgroup.zpowers phi).subtype 1 g
        rw [map_one,MulAut.one_apply]
        exact hgc.eq
      · simp only [SemidirectProduct.mul_right,SemidirectProduct.right_inl,mul_one,one_mul]
    rw [he,mul_assoc,mul_inv_cancel,mul_one]
    exact Subgroup.mem_map.mpr ⟨phi d,hpd,rfl⟩

end Feit.E6ZeroOrientedSameBDiagonalR57
