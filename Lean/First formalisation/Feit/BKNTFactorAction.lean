import Feit.BKNTPrimitiveInputs
import Feit.SimpleProductAutomorphisms

/-! The actual coordinate permutation gives exactly the action on the
factor preimages appearing in BKNT Theorem 4.3. -/

noncomputable section
namespace Feit.BKNT

variable {G S : Type} [Group G] [Group S] [Finite S] [IsSimpleGroup S]
  (hna : ∃ x y : S, x * y ≠ y * x)
  (K : Subgroup G) {d : ℕ}
  (e : K ⧸ Subgroup.center K ≃* (Fin d → S))

local notation "φ" => e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center K))

/-- Exact action on factor preimages, proved from the literal quotient
projection and the already-derived simple-product coordinate permutation. -/
theorem factorPreimage_map_of_projection (a : MulAut K) (b : MulAut (Fin d → S))
    (hcompat : ∀ k, φ (a k) = b (φ k)) (i j : Fin d)
    (hij : SimpleProductAutomorphisms.permutation hna b i = j) :
    (factorPreimage K d e i).map a.toMonoidHom = factorPreimage K d e j := by
  apply le_antisymm
  · rintro x ⟨k, hk, rfl⟩
    obtain ⟨s, hs⟩ := hk
    refine ⟨SimpleProductAutomorphisms.componentAut b i s, ?_⟩
    change Pi.mulSingle j _ = φ (a k)
    rw [hcompat, ← hs]
    change Pi.mulSingle j _ = b (Pi.mulSingle i s)
    rw [SimpleProductAutomorphisms.map_mulSingle hna, hij]
  · intro x hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨a.symm x, ?_, a.apply_symm_apply x⟩
    refine ⟨(SimpleProductAutomorphisms.componentAut b i).symm t, ?_⟩
    change Pi.mulSingle i _ = φ (a.symm x)
    apply b.injective
    rw [SimpleProductAutomorphisms.map_mulSingle hna, hij, MulEquiv.apply_symm_apply]
    have hc := hcompat (a.symm x)
    rw [a.apply_symm_apply] at hc
    exact ht.trans hc

end Feit.BKNT
