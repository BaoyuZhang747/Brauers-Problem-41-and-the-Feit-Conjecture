import Feit.E6OriginalBaseLineR38

/-! Lower intersection, properness and field of the same E6 carrier.
The source identity Delta intersect S = Delta^3 is substituted only after
the literal subgroup intersection below has been derived. -/

noncomputable section
namespace Feit.E6OriginalLowerConclusionR38

variable {G : Type*} [Group G]

/-- The lower subgroup is the original L times the actual diagonal kernel. -/
theorem lower_intersection (L Delta S : Subgroup G) (hLS : L ≤ S)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : G) (d : G)) :
    (L ⊔ Delta) ⊓ S = L ⊔ (Delta ⊓ S) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨l, d, he⟩ := E6OriginalBaseLineR38.product_form L Delta hc ⟨x, hx.1⟩
    change (l : G) * (d : G) = x at he
    have hdS : (d : G) ∈ S := by
      apply (S.mul_mem_cancel_left (hLS l.property)).mp
      rw [he]
      exact hx.2
    rw [← he]
    exact (L ⊔ (Delta ⊓ S)).mul_mem
      ((show L ≤ L ⊔ (Delta ⊓ S) from le_sup_left) l.property)
      ((show Delta ⊓ S ≤ L ⊔ (Delta ⊓ S) from le_sup_right) ⟨d.property, hdS⟩)
  · apply sup_le
    · exact le_inf le_sup_left hLS
    · exact le_inf (inf_le_left.trans le_sup_right) inf_le_right

/-- The abelian lower carrier is proper in the original nonabelian S. -/
theorem lower_proper (H S L Delta : Subgroup G)
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : G) (d : G))
    (hMC : H ⊓ S ≤ L ⊔ Delta) (hnoncomm : ¬ IsMulCommutative S) :
    H ⊓ S < S := by
  refine lt_iff_le_not_ge.mpr ⟨inf_le_right, ?_⟩
  intro hSM
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨l, d, hx⟩ := E6OriginalBaseLineR38.product_form L Delta hc
    ⟨(x : G), hMC (hSM x.property)⟩
  obtain ⟨l', d', hy⟩ := E6OriginalBaseLineR38.product_form L Delta hc
    ⟨(y : G), hMC (hSM y.property)⟩
  change (l : G) * (d : G) = (x : G) at hx
  change (l' : G) * (d' : G) = (y : G) at hy
  have hll : Commute (l : G) (l' : G) :=
    congrArg (fun z : L => (z : G)) (mul_comm' l l')
  have hdd : Commute (d : G) (d' : G) :=
    congrArg (fun z : Delta => (z : G)) (mul_comm' d d')
  have he := (hll.mul_right (hc l d')).mul_left
    ((hc l' d).symm.mul_right hdd)
  apply Subtype.ext
  change (x : G) * (y : G) = (y : G) * (x : G)
  rw [← hx, ← hy]
  exact he.eq

/-- The restriction of this Y has exactly the field of its same L-values. -/
theorem lower_field (H S C L : Subgroup G)
    (hCH : C ≤ H) (hLC : L ≤ C) (hLS : L ≤ S) (hMC : H ⊓ S ≤ C)
    (lam : L →* ℂˣ) (beta : C →* ℂˣ) (Y : H →* ℂˣ)
    (hY : ∀ c : C, Y (Subgroup.inclusion hCH c) = beta c)
    (hbeta : ∀ l : L, beta (Subgroup.inclusion hLC l) = lam l)
    (hfield : characterField (fun c => (beta c : ℂ)) =
      characterField (fun l => (lam l : ℂ))) :
    characterField (fun x : (H ⊓ S : Subgroup G) =>
      (Y (Subgroup.inclusion inf_le_left x) : ℂ)) =
        characterField (fun l => (lam l : ℂ)) := by
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro x
    let c : C := ⟨(x : G), hMC x.property⟩
    have he : Subgroup.inclusion inf_le_left x = Subgroup.inclusion hCH c := rfl
    rw [he, hY, ← hfield]
    exact mem_characterField (fun c => (beta c : ℂ)) c
  · apply characterField_le_iff.mpr
    intro l
    let m : (H ⊓ S : Subgroup G) := ⟨(l : G), hCH (hLC l.property), hLS l.property⟩
    have he : Subgroup.inclusion inf_le_left m =
        Subgroup.inclusion hCH (Subgroup.inclusion hLC l) := rfl
    have hv : Y (Subgroup.inclusion inf_le_left m) = lam l := by
      rw [he, hY, hbeta]
    rw [← hv]
    exact mem_characterField (fun x : (H ⊓ S : Subgroup G) =>
      (Y (Subgroup.inclusion inf_le_left x) : ℂ)) m

/-- Adjoining the same diagonal subgroup changes a D-supplement into an S-supplement. -/
theorem original_cover (S Delta D H : Subgroup G)
    (hSD : S ⊔ Delta = D) (hDeltaH : Delta ≤ H) (hDH : D ⊔ H = ⊤) :
    S ⊔ H = ⊤ := by
  calc
    S ⊔ H = (S ⊔ Delta) ⊔ H := by
      rw [sup_assoc, sup_eq_right.mpr hDeltaH]
    _ = D ⊔ H := by rw [hSD]
    _ = ⊤ := hDH

end Feit.E6OriginalLowerConclusionR38
