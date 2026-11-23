import Feit.SurjectiveCentralLift
import Feit.PerfectCommutators
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Constructing the central product cover from the quotient components

Starting with an actual central surjection onto a finite product of perfect
groups, we form the preimages of the coordinate factors and their derived
subgroups. These are perfect central covers of the factors. Universal covers
then give commuting component maps, whose product is proved surjective with
central kernel. Existence of the universal covers remains explicit input.
-/

noncomputable section

namespace Feit

open scoped commutatorElement

section CentralDerived

variable {E S : Type*} [Group E] [Group S] [Group.IsPerfect S]

/-- The quotient by the kernel of a surjection onto a perfect group is perfect. -/
theorem quotientKer_isPerfect (p : E →* S) (hp : Function.Surjective p) :
    Group.IsPerfect (E ⧸ p.ker) :=
  Group.IsPerfect.ofSurjective
    (f := (QuotientGroup.quotientKerEquivOfSurjective p hp).symm.toMonoidHom)
    (QuotientGroup.quotientKerEquivOfSurjective p hp).symm.surjective

/-- The derived subgroup of an actual central extension of a perfect group
is perfect. -/
theorem derived_isPerfect_of_central_surjection (p : E →* S)
    (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center E) :
    Group.IsPerfect (commutator E) := by
  let : Group.IsPerfect (E ⧸ p.ker) := quotientKer_isPerfect p hp
  exact commutator_isPerfect_of_central_perfect_quotient p.ker hc

theorem derived_projection_surjective (p : E →* S) (hp : Function.Surjective p) :
    Function.Surjective (p.comp (commutator E).subtype) := by
  have hr : (commutator E).map p = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective p hp,
      ← commutator_def, Group.IsPerfect.commutator_eq_top]
  intro s
  have hs : s ∈ (commutator E).map p := by rw [hr]; trivial
  obtain ⟨e, he, hes⟩ := hs
  exact ⟨⟨e, he⟩, hes⟩

omit [Group.IsPerfect S] in
theorem derived_projection_central_kernel (p : E →* S)
    (hc : p.ker ≤ Subgroup.center E) :
    (p.comp (commutator E).subtype).ker ≤ Subgroup.center (commutator E) := by
  intro e he
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp (hc he) (x : E)

end CentralDerived

section CoordinatePreimages

universe u v
variable {ι : Type v} [DecidableEq ι] {N : Type u} [Group N]
  {S : ι → Type u} [∀ i, Group (S i)]

/-- The literal preimage of one coordinate subgroup of the product quotient. -/
def coordinatePreimage (φ : N →* ∀ i, S i) (i : ι) : Subgroup N :=
  (MonoidHom.mulSingle S i).range.comap φ

/-- Projection from that preimage to its corresponding quotient factor. -/
def coordinateProjection (φ : N →* ∀ i, S i) (i : ι) :
    coordinatePreimage φ i →* S i :=
  (Pi.evalMonoidHom S i).comp (φ.comp (coordinatePreimage φ i).subtype)

theorem coordinatePreimage_image (φ : N →* ∀ i, S i) (i : ι)
    (n : coordinatePreimage φ i) :
    φ n = Pi.mulSingle i (coordinateProjection φ i n) := by
  obtain ⟨s, hs⟩ := n.property
  change Pi.mulSingle i s = φ n at hs
  change φ n = Pi.mulSingle i (φ n i)
  rw [← hs]
  simp

theorem coordinateProjection_surjective (φ : N →* ∀ i, S i)
    (hφ : Function.Surjective φ) (i : ι) :
    Function.Surjective (coordinateProjection φ i) := by
  intro s
  obtain ⟨n, hn⟩ := hφ (Pi.mulSingle i s)
  refine ⟨⟨n, ⟨s, hn.symm⟩⟩, ?_⟩
  change φ n i = s
  rw [hn]
  simp

theorem coordinateProjection_central_kernel (φ : N →* ∀ i, S i)
    (hc : φ.ker ≤ Subgroup.center N) (i : ι) :
    (coordinateProjection φ i).ker ≤ Subgroup.center (coordinatePreimage φ i) := by
  intro n hn
  have hnφ : φ (n : N) = 1 := by
    rw [coordinatePreimage_image φ i n]
    change Pi.mulSingle i (coordinateProjection φ i n) = 1
    rw [show coordinateProjection φ i n = 1 from hn]
    simp
  apply Subgroup.mem_center_iff.mpr
  intro m
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp (hc hnφ) (m : N)

/-- The actual derived subgroup of the coordinate preimage. -/
abbrev derivedComponent (φ : N →* ∀ i, S i) (i : ι) :=
  commutator (coordinatePreimage φ i)

def derivedComponentInclusion (φ : N →* ∀ i, S i) (i : ι) :
    derivedComponent φ i →* N :=
  (coordinatePreimage φ i).subtype.comp (derivedComponent φ i).subtype

def derivedComponentProjection (φ : N →* ∀ i, S i) (i : ι) :
    derivedComponent φ i →* S i :=
  (coordinateProjection φ i).comp (derivedComponent φ i).subtype

theorem derivedComponent_perfect [∀ i, Group.IsPerfect (S i)]
    (φ : N →* ∀ i, S i) (hφ : Function.Surjective φ)
    (hc : φ.ker ≤ Subgroup.center N) (i : ι) :
    Group.IsPerfect (derivedComponent φ i) :=
  derived_isPerfect_of_central_surjection (coordinateProjection φ i)
    (coordinateProjection_surjective φ hφ i) (coordinateProjection_central_kernel φ hc i)

theorem derivedComponentProjection_surjective [∀ i, Group.IsPerfect (S i)]
    (φ : N →* ∀ i, S i) (hφ : Function.Surjective φ) (i : ι) :
    Function.Surjective (derivedComponentProjection φ i) :=
  derived_projection_surjective (coordinateProjection φ i)
    (coordinateProjection_surjective φ hφ i)

theorem derivedComponentProjection_central_kernel (φ : N →* ∀ i, S i)
    (hc : φ.ker ≤ Subgroup.center N) (i : ι) :
    (derivedComponentProjection φ i).ker ≤ Subgroup.center (derivedComponent φ i) :=
  derived_projection_central_kernel (coordinateProjection φ i)
    (coordinateProjection_central_kernel φ hc i)

theorem derivedComponentInclusion_projection (φ : N →* ∀ i, S i) (i : ι)
    (x : derivedComponent φ i) :
    φ (derivedComponentInclusion φ i x) = Pi.mulSingle i (derivedComponentProjection φ i x) :=
  coordinatePreimage_image φ i x.val

end CoordinatePreimages

section ProductMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : Type*} [Group N] {S T : ι → Type*} [∀ i, Group (S i)] [∀ i, Group (T i)]

omit [Fintype ι] in
/-- Component maps from perfect groups commute because their images commute
modulo the actual central kernel. -/
theorem coordinate_component_maps_commute [∀ i, Group.IsPerfect (T i)]
    (φ : N →* ∀ i, S i) (hc : φ.ker ≤ Subgroup.center N)
    (f : ∀ i, T i →* N) (p : ∀ i, T i →* S i)
    (hcompat : ∀ i x, φ (f i x) = Pi.mulSingle i (p i x)) :
    Pairwise fun i j => ∀ x y, Commute (f i x) (f j y) := by
  intro i j hij x y
  let : Group.IsPerfect (f i).range := Group.IsPerfect.range (f i)
  have hcomm : ⁅(f i).range, (f j).range⁆ ≤ Subgroup.center N := by
    apply le_trans _ hc
    apply Subgroup.commutator_le.mpr
    rintro a ⟨a', rfl⟩ b ⟨b', rfl⟩
    change φ ⁅f i a', f j b'⁆ = 1
    rw [map_commutatorElement, hcompat, hcompat]
    exact (Pi.mulSingle_commute hij (p i a') (p j b')).commutator_eq
  have hbot := commutator_eq_bot_of_perfect_of_le_center (f i).range (f j).range hcomm
  have hxy := Subgroup.commutator_mem_commutator
    (show f i x ∈ (f i).range from ⟨x, rfl⟩)
    (show f j y ∈ (f j).range from ⟨y, rfl⟩)
  rw [hbot] at hxy
  exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hxy)

/-- The product homomorphism projects to the coordinatewise product of the
given factor projections. -/
theorem componentProductMap_projection (φ : N →* ∀ i, S i)
    (f : ∀ i, T i →* N) (p : ∀ i, T i →* S i)
    (hcomm : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y))
    (hcompat : ∀ i x, φ (f i x) = Pi.mulSingle i (p i x)) :
    φ.comp (MonoidHom.noncommPiCoprod f hcomm) = MonoidHom.piMap p := by
  apply MonoidHom.pi_ext
  intro i x
  rw [MonoidHom.comp_apply, MonoidHom.noncommPiCoprod_mulSingle, hcompat]
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [MonoidHom.piMap, Pi.mulSingle_eq_of_ne h]

/-- Surjectivity of the component projections and perfectness of the target
force the constructed product homomorphism to be surjective. -/
theorem componentProductMap_surjective [Group.IsPerfect N]
    (φ : N →* ∀ i, S i) (hc : φ.ker ≤ Subgroup.center N)
    (f : ∀ i, T i →* N) (p : ∀ i, T i →* S i)
    (hp : ∀ i, Function.Surjective (p i))
    (hcomm : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y))
    (hcompat : ∀ i x, φ (f i x) = Pi.mulSingle i (p i x)) :
    Function.Surjective (MonoidHom.noncommPiCoprod f hcomm) := by
  apply surjective_of_surjective_comp_central _ φ _ hc
  rw [componentProductMap_projection φ f p hcomm hcompat]
  intro s
  choose t ht using fun i => hp i (s i)
  exact ⟨t, funext ht⟩

/-- The product-map kernel is central when each coordinate projection has
central kernel. This is an actual subgroup inclusion in the product group. -/
theorem componentProductMap_central_kernel (φ : N →* ∀ i, S i)
    (f : ∀ i, T i →* N) (p : ∀ i, T i →* S i)
    (hp : ∀ i, (p i).ker ≤ Subgroup.center (T i))
    (hcomm : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y))
    (hcompat : ∀ i x, φ (f i x) = Pi.mulSingle i (p i x)) :
    (MonoidHom.noncommPiCoprod f hcomm).ker ≤ Subgroup.center (∀ i, T i) := by
  intro t ht
  have hproj : MonoidHom.piMap p t = 1 := by
    rw [← componentProductMap_projection φ f p hcomm hcompat]
    change φ (MonoidHom.noncommPiCoprod f hcomm t) = 1
    rw [show MonoidHom.noncommPiCoprod f hcomm t = 1 from ht, map_one]
  apply Subgroup.mem_center_iff.mpr
  intro x
  ext i
  apply Subgroup.mem_center_iff.mp (hp i ?_) (x i)
  exact congrFun hproj i

end ProductMap

section DerivedProduct

universe u v
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
  {N : Type u} [Group N] {S : ι → Type u} [∀ i, Group (S i)]
  [∀ i, Group.IsPerfect (S i)]

omit [Fintype ι] [∀ i, Group.IsPerfect (S i)] in
theorem derivedComponentInclusion_injective (φ : N →* ∀ i, S i) (i : ι) :
    Function.Injective (derivedComponentInclusion φ i) :=
  Subtype.coe_injective.comp Subtype.coe_injective

omit [Fintype ι] in
/-- Derived preimages of distinct coordinate factors commute in the actual
ambient group. -/
theorem derivedComponent_maps_commute (φ : N →* ∀ i, S i)
    (hφ : Function.Surjective φ) (hc : φ.ker ≤ Subgroup.center N) :
    Pairwise fun i j => ∀ x y,
      Commute (derivedComponentInclusion φ i x) (derivedComponentInclusion φ j y) := by
  let : ∀ i, Group.IsPerfect (derivedComponent φ i) :=
    fun i => derivedComponent_perfect φ hφ hc i
  exact coordinate_component_maps_commute φ hc (derivedComponentInclusion φ)
    (derivedComponentProjection φ) (derivedComponentInclusion_projection φ)

/-- Multiply the actual commuting derived preimages in the ambient group. -/
def derivedComponentProductMap (φ : N →* ∀ i, S i)
    (hφ : Function.Surjective φ) (hc : φ.ker ≤ Subgroup.center N) :
    (∀ i, derivedComponent φ i) →* N :=
  MonoidHom.noncommPiCoprod (derivedComponentInclusion φ)
    (derivedComponent_maps_commute φ hφ hc)

/-- Perfectness removes the central supplement: the derived component
product is the entire ambient group. -/
theorem derivedComponentProductMap_surjective [Group.IsPerfect N]
    (φ : N →* ∀ i, S i) (hφ : Function.Surjective φ)
    (hc : φ.ker ≤ Subgroup.center N) :
    Function.Surjective (derivedComponentProductMap φ hφ hc) :=
  componentProductMap_surjective φ hc (derivedComponentInclusion φ)
    (derivedComponentProjection φ) (derivedComponentProjection_surjective φ hφ)
    (derivedComponent_maps_commute φ hφ hc) (derivedComponentInclusion_projection φ)

/-- In subgroup language, the derived preimages generate the ambient group. -/
theorem derivedComponent_ranges_iSup_eq_top [Group.IsPerfect N]
    (φ : N →* ∀ i, S i) (hφ : Function.Surjective φ)
    (hc : φ.ker ≤ Subgroup.center N) :
    (⨆ i, (derivedComponentInclusion φ i).range) = ⊤ := by
  rw [← MonoidHom.noncommPiCoprod_range (derivedComponentInclusion φ)
    (hcomm := derivedComponent_maps_commute φ hφ hc)]
  exact MonoidHom.range_eq_top_of_surjective _
    (derivedComponentProductMap_surjective φ hφ hc)

end DerivedProduct

section UniversalProduct

universe u v
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
  {N : Type u} [Group N] [Group.IsPerfect N]
  {S T : ι → Type u} [∀ i, Group (S i)] [∀ i, Group (T i)]
  [∀ i, Group.IsPerfect (S i)]

/-- Actual universal perfect covers of the coordinate factors give an actual
surjection from their direct product to the perfect central extension, with
central kernel and the required coordinatewise projection identity.

No cover existence theorem, component lift, or desired product-map surjectivity
is an assumption. The universal-cover objects are the explicit source input.
Centerlessness and a nonempty index set are unnecessary for this construction. -/
theorem exists_product_universal_central_cover
    (φ : N →* ∀ i, S i) (hφ : Function.Surjective φ)
    (hc : φ.ker ≤ Subgroup.center N)
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i)) :
    ∃ F : (∀ i, T i) →* N,
      Function.Surjective F ∧ F.ker ≤ Subgroup.center (∀ i, T i) ∧
        φ.comp F = MonoidHom.piMap (fun i => (C i).projection) := by
  let : ∀ i, Group.IsPerfect (T i) := fun i => (C i).perfect
  let : ∀ i, Group.IsPerfect (derivedComponent φ i) :=
    fun i => derivedComponent_perfect φ hφ hc i
  have hlifts : ∀ i, ∃ f : T i →* derivedComponent φ i,
      Function.Surjective f ∧
        (derivedComponentProjection φ i).comp f = (C i).projection := fun i =>
    (C i).exists_surjective_lift (derivedComponentProjection φ i)
      (derivedComponentProjection_surjective φ hφ i)
      (derivedComponentProjection_central_kernel φ hc i)
  choose f _hf hprojection using hlifts
  let g : ∀ i, T i →* N := fun i => (derivedComponentInclusion φ i).comp (f i)
  have hcompat : ∀ i x, φ (g i x) = Pi.mulSingle i ((C i).projection x) := by
    intro i x
    change φ (derivedComponentInclusion φ i (f i x)) = _
    rw [derivedComponentInclusion_projection]
    exact congrArg (Pi.mulSingle i)
      (congrArg (fun p : T i →* S i => p x) (hprojection i))
  have hcomm := coordinate_component_maps_commute φ hc g
    (fun i => (C i).projection) hcompat
  refine ⟨MonoidHom.noncommPiCoprod g hcomm, ?_, ?_, ?_⟩
  · exact componentProductMap_surjective φ hc g (fun i => (C i).projection)
      (fun i => (C i).surjective) hcomm hcompat
  · exact componentProductMap_central_kernel φ g (fun i => (C i).projection)
      (fun i => (C i).central_kernel) hcomm hcompat
  · exact componentProductMap_projection φ g (fun i => (C i).projection) hcomm hcompat

end UniversalProduct

end Feit
