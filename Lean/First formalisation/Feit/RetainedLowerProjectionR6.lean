import Feit.RetainedParabolicLiftR6

/-! The retained lift preserves the literal lower intersection. Its induced
Levi action preserves the lower image through the actual projection square. -/

noncomputable section
namespace Feit.RetainedLowerProjectionR6

variable {G N L : Type*} [Group G] [Group N] [Group L] [Finite G] [Finite N]
  (j : N →* G) (U : Subgroup N) (b : BKNT.subgroupAutomorphisms U)
  (E : MulAut G) (hE : ∀ x, E (j x)=j (b.val x))
  (P : Subgroup G) (EP : MulAut P) (hEP : ∀ t, (EP t).val=E t.val)

include hE hEP in
theorem lower_parabolic_mem_iff (t : P) :
    EP t ∈ j.range.subgroupOf P ↔ t ∈ j.range.subgroupOf P := by
  change (EP t).val ∈ j.range ↔ t.val ∈ j.range
  rw [hEP]
  exact RetainedParabolicLiftR6.range_mem_iff j U b E hE t.val

variable (f : P →* L) (EL : MulAut L) (hsquare : ∀ t, f (EP t)=EL (f t))
  (D : Subgroup L) (hD : (j.range.subgroupOf P).map f=D)

include hE hEP hsquare hD in
theorem lower_levi_mem_iff (y : L) : EL y ∈ D ↔ y ∈ D := by
  let bp : BKNT.subgroupAutomorphisms (j.range.subgroupOf P) :=
    ⟨EP,lower_parabolic_mem_iff j U b E hE P EP hEP⟩
  have h := RetainedParabolicLiftR6.image_mem_iff f (j.range.subgroupOf P) bp EL
    (fun t => (hsquare t).symm) y
  rw [hD] at h
  exact h

end Feit.RetainedLowerProjectionR6
