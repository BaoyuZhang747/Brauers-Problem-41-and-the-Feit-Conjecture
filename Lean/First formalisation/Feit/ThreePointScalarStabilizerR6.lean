import Feit.WeightedScalarStabilizerR6

/-! A free scalar action on three actual supported points is either trivial
or transitive. No scalar orbit cardinality is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.ThreePointScalarStabilizerR6
open WeightedScalarStabilizerR6

private theorem three_cycle {X : Type*} {a b c : X} (hab : a≠b) (hac : a≠c)
    (hbc : b≠c) (f : X→X) (hf : Function.Injective f)
    (hp : ∀x,x=a ∨ x=b ∨ x=c → f x=a ∨ f x=b ∨ f x=c)
    (hn : ∀x,f x≠x) (ha : f a=b) : f b=c := by
  rcases hp b (Or.inr (Or.inl rfl)) with hb | hb | hb
  · rcases hp c (Or.inr (Or.inr rfl)) with hc | hc | hc
    · exact False.elim (hbc (hf (hb.trans hc.symm)))
    · exact False.elim (hac (hf (ha.trans hc.symm)))
    · exact False.elim (hn c hc)
  · exact False.elim (hn b hb)
  · exact hb

theorem stabilizer_eq_bot_of_not_one_orbit {G : Type*} [CommGroup G]
    (w : G→ℕ) (a b c : G) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hs : ∀x,x∈support w ↔ x=a ∨ x=b ∨ x=c)
    (hnot : ¬∃y,y∈support w ∧ ∀x∈support w,y⁻¹*x∈stabilizer w) :
    stabilizer w=⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  change g=1
  by_contra hgone
  have hn (x : G) : g*x≠x := by
    intro h
    apply hgone
    exact mul_right_cancel (h.trans (one_mul x).symm)
  have hp (x : G) (hx : x=a ∨ x=b ∨ x=c) : g*x=a ∨ g*x=b ∨ g*x=c :=
    (hs (g*x)).mp ((mul_mem_support_iff w hg x).mpr ((hs x).mpr hx))
  have hc : a⁻¹*(g*a)∈stabilizer w := by
    simpa [mul_comm,mul_left_comm,mul_assoc] using hg
  have hc2 : a⁻¹*(g*(g*a))∈stabilizer w := by
    rw [show a⁻¹*(g*(g*a))=g*g by
      calc
        _=(a⁻¹*a)*(g*g) := by ac_rfl
        _=g*g := by simp]
    exact (stabilizer w).mul_mem hg hg
  apply hnot
  refine ⟨a,(hs a).mpr (Or.inl rfl),fun x hx => ?_⟩
  rcases hp a (Or.inl rfl) with hga | hga | hga
  · exact False.elim (hn a hga)
  · have hgb := three_cycle hab hac hbc (fun x => g*x) (fun _ _ h => mul_left_cancel h) hp hn hga
    rcases (hs x).mp hx with hx | hx | hx
    · subst x; simp
    · simpa only [hga,hx] using hc
    · simpa only [hga,hgb,hx] using hc2
  · have hgc := three_cycle hac hab hbc.symm (fun x => g*x) (fun _ _ h => mul_left_cancel h)
        (fun x hx => by
          rcases hp x (by tauto) with h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)) hn hga
    rcases (hs x).mp hx with hx | hx | hx
    · subst x; simp
    · simpa only [hga,hgc,hx] using hc2
    · simpa only [hga,hx] using hc

end Feit.ThreePointScalarStabilizerR6
