import Feit.B3MixedOriginalLowerCentreR51
import Feit.E6OriginalBorelAmbientR44
import Feit.E6LiteralNormalRestrictionR44

/-! Original ninth lower: extend the root-pair line trivially over the
third-pair torus, then over the SAME positive-field actor. The actor fixes
the prime-field root pair and preserves that torus. The root pair lies in
the actual spinor kernel, so restriction to the original normal subgroup
still has exactly the root-pair field, regardless of the larger torus. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalNinthLowerR51
open E6OriginalBorelAmbientR44 E6LiteralNormalRestrictionR44

variable {G O : Type} [Group G] [Finite G] [Group O]

theorem original_ninth_lower (a : O →* MulAut G) [Finite (G ⋊[a] O)]
    (S T R : Subgroup G) (hRS : R ≤ S)
    (hc : ∀ t : T, ∀ r : R, Commute (t : G) (r : G)) (hd : Disjoint T R)
    (hT : ∀ o t, t ∈ T → a o t ∈ T)
    (hR : ∀ o (r : R), a o (r : G) = r)
    (beta : R →* ℂˣ) :
    ∃ hU : ∀ o u, u ∈ T ⊔ R → a o u ∈ T ⊔ R,
    ∃ Y : lower a (T ⊔ R) hU →* ℂˣ,
      characterField (fun h => (Y h : ℂ)) = characterField (fun r => (beta r : ℂ)) ∧
      characterField (fun m : (embedded a S ⊓ lower a (T ⊔ R) hU : Subgroup (G ⋊[a] O)) =>
        (Y (Subgroup.inclusion inf_le_right m) : ℂ)) = characterField (fun r => (beta r : ℂ)) := by
  let U := T ⊔ R
  let e := FixedCoverCarrierLineR36.productEquiv T R hc hd
  obtain ⟨beta0, hbT, hbR, hbfield⟩ := B3MixedOriginalLowerCentreR51.central_trivial_line T R hc hd beta
  have hU : ∀ o u, u ∈ U → a o u ∈ U := by
    intro o u hu
    obtain ⟨v, hv⟩ := e.surjective (⟨u, hu⟩ : U)
    have he : u = (v.1 : G) * (v.2 : G) := (congrArg Subtype.val hv).symm
    rw [he, map_mul, hR]
    exact Subgroup.mul_mem_sup (hT o _ v.1.property) v.2.property
  have hbInv : ∀ o (u : U), beta0 ⟨a o (u : G), hU o _ u.property⟩ = beta0 u := by
    intro o u
    obtain ⟨v, rfl⟩ := e.surjective u
    have he : (⟨a o (e v : G), hU o _ (e v).property⟩ : U) =
        e (⟨a o (v.1 : G), hT o _ v.1.property⟩, v.2) := by
      apply Subtype.ext
      change a o ((v.1 : G) * (v.2 : G)) = a o (v.1 : G) * (v.2 : G)
      rw [map_mul, hR]
    have hb (t : T) (r : R) : beta0 (e (t, r)) = beta r := by
      have he' : e (t, r) =
          Subgroup.inclusion (show T ≤ U from le_sup_left) t *
          Subgroup.inclusion (show R ≤ U from le_sup_right) r := Subtype.ext rfl
      rw [he', map_mul, hbT, hbR, one_mul]
    rw [he, hb, hb]
  let H := lower a U hU
  let Y : H →* ℂˣ :=
    { toFun := fun h => beta0 ⟨h.val.left, h.property⟩
      map_one' := beta0.map_one
      map_mul' := by
        intro x y
        change beta0 ⟨x.val.left * a x.val.right y.val.left, _⟩ = _
        have he : (⟨x.val.left * a x.val.right y.val.left, _⟩ : U) =
            (⟨x.val.left, x.property⟩ : U) * ⟨a x.val.right y.val.left, hU _ _ y.property⟩ := rfl
        rw [he, map_mul]
        exact congrArg (fun z : ℂˣ => beta0 ⟨x.val.left, x.property⟩ * z)
          (hbInv x.val.right ⟨y.val.left, y.property⟩) }
  have hfield : characterField (fun h : H => (Y h : ℂ)) = characterField (fun r => (beta r : ℂ)) := by
    have hs : Function.Surjective (fun h : H => (⟨h.val.left, h.property⟩ : U)) := by
      intro u
      exact ⟨⟨SemidirectProduct.inl (u : G), u.property⟩, rfl⟩
    exact (characterField_comp_eq_of_surjective (fun u : U => (beta0 u : ℂ)) _ hs).trans hbfield
  refine ⟨hU, Y, hfield, le_antisymm ?_ ?_⟩
  · exact (characterField_comp_le (fun h : H => (Y h : ℂ))
      (Subgroup.inclusion (show embedded a S ⊓ H ≤ H from inf_le_right))).trans hfield.le
  · apply characterField_mono_range
    rintro _ ⟨r, rfl⟩
    let x : (embedded a S ⊓ H : Subgroup (G ⋊[a] O)) :=
      ⟨SemidirectProduct.inl (r : G), ⟨⟨r, hRS r.property, rfl⟩,
        (show R ≤ U from le_sup_right) r.property⟩⟩
    refine ⟨x, ?_⟩
    change (beta0 (Subgroup.inclusion (show R ≤ U from le_sup_right) r) : ℂ) = (beta r : ℂ)
    rw [hbR]

end Feit.B3MixedOriginalNinthLowerR51
