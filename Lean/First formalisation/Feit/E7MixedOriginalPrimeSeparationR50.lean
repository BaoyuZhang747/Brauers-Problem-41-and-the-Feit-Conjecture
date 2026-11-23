import Feit.E7MixedOriginalCentralSeparationR49
import Feit.E7MixedOriginalPrimeLeviR49

/-! Apply the retained sixth-coordinate separation to the SAME original
E6 subgroup and the full selected SL3 x SL2 image. The literal cyclic/unipotent
lower subgroup is contained in that image for every choice of d. Thus no
chosen lower/torus disjointness is a source premise. The centre and selected
Levi torus coordinates are the precise original root-datum inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalPrimeSeparationR50
open E7MixedOriginalPrimeLeviR49

variable {F E X R : Type} [Field F] [Field E] [Algebra F E]
  [Group X] [Group R]
  (iota : Levi F →* X) (C T0 : Subgroup X) (hC : iota.range ≤ C)
  (T : Subgroup C) (z : T) (sixth : T →* R)
  (horder : orderOf (sixth z) = 3)
  (hcenter : ∀ x : C, x ∈ Subgroup.center C →
    ∃ n : Fin 3, x = (z.val) ^ n.val)
  (hsmall : ∀ x : T, x.val ∈ iota.range.subgroupOf C → sixth x = 1)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))

include hC horder hcenter hsmall hcentral in
theorem original_full_prime_image_disjoint : Disjoint iota.range T0 := by
  have hd := E7MixedOriginalCentralSeparationR49.original_torus_disjoint
    T (iota.range.subgroupOf C) z sixth horder hcenter hsmall
    C.subtype Subtype.val_injective T0 (fun t c => (hcentral c t).symm)
  simpa only [Subgroup.map_subgroupOf_eq_of_le hC] using hd

include hC horder hcenter hsmall hcentral in
theorem original_lower_torus_disjoint (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Disjoint (E7MixedOriginalPrimeLeviR49.lower iota basis d) T0 := by
  have hd := original_full_prime_image_disjoint iota C T0 hC T z sixth
    horder hcenter hsmall hcentral
  apply Subgroup.disjoint_def.mpr
  intro x hx ht
  obtain ⟨a, ha⟩ := hx
  apply Subgroup.disjoint_def.mp hd (show x ∈ iota.range from ?_) ht
  exact ⟨factorsInclusion basis d a, ha⟩

#check original_full_prime_image_disjoint
#check original_lower_torus_disjoint
end Feit.E7MixedOriginalPrimeSeparationR50
