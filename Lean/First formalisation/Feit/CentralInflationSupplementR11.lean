import Feit.CentralInflationGeometryR11
import Feit.MatchedSurjectivePullback

/-! The literal inverse-image supplement and proper intersection in
cla:central-inflation. Factorisation and properness are transported from
the original inner subgroup; centralizer containment is derived separately. -/
noncomputable section
namespace Feit.CentralInflationSupplementR11
open CentralInflationGeometryR11

variable {N : Type*} [Group N] (A : Subgroup (MulAut N))
  (hA : ∀ n : N, MulAut.conj n ∈ A) (U : Subgroup A)

theorem action_finite [Finite N] : Finite A :=
  Finite.of_injective (fun a : A => fun n : N => (a : MulAut N) n) (by
    intro a b h
    apply Subtype.ext
    ext n
    exact congrFun h n)

instance innerSubgroup_normal : (innerSubgroup A hA).Normal := by
  rw [← normal_map A hA]
  exact Subgroup.Normal.map inferInstance _ (projection_surjective A hA)

def lower : Subgroup (Ambient A) := U.comap (projection A hA)

theorem normal_le : normal A ≤ (innerSubgroup A hA).comap (projection A hA) := by
  rintro x ⟨n, rfl⟩
  change projection A hA (SemidirectProduct.inl n) ∈ innerSubgroup A hA
  rw [projection_inl]
  exact ⟨n, rfl⟩

def normalMap : normal A →* innerSubgroup A hA :=
  MatchedSurjectivePullback.normalMap (projection A hA) (normal A)
    (innerSubgroup A hA) (normal_le A hA)

theorem normalMap_surjective : Function.Surjective (normalMap A hA) :=
  MatchedSurjectivePullback.normalMap_surjective (projection A hA) (normal A)
    (innerSubgroup A hA) (normal_le A hA) (normal_map A hA)

def lowerMap : lower A hA U →* U :=
  MatchedSurjectivePullback.lowerMap (projection A hA) U

theorem lowerMap_surjective : Function.Surjective (lowerMap A hA U) := by
  intro u
  obtain ⟨x, hx⟩ := projection_surjective A hA u
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  change projection A hA x ∈ U
  rw [hx]
  exact u.property

def intersectionMap : (normal A ⊓ lower A hA U : Subgroup (Ambient A)) →*
    (innerSubgroup A hA ⊓ U : Subgroup A) :=
  MatchedSurjectivePullback.intersectionMap (projection A hA) (normal A)
    (innerSubgroup A hA) U (normal_le A hA)

theorem intersectionMap_surjective : Function.Surjective (intersectionMap A hA U) :=
  MatchedSurjectivePullback.intersectionMap_surjective (projection A hA) (normal A)
    (innerSubgroup A hA) U (normal_le A hA) (normalMap_surjective A hA)

@[simp] theorem normalMap_coe (n : normal A) :
    (normalMap A hA n : A) = projection A hA n := rfl

@[simp] theorem lowerMap_coe (u : lower A hA U) :
    (lowerMap A hA U u : A) = projection A hA u := rfl

@[simp] theorem intersectionMap_coe
    (m : (normal A ⊓ lower A hA U : Subgroup (Ambient A))) :
    (intersectionMap A hA U m : A) = projection A hA m := rfl

theorem centralizer_le : Subgroup.centralizer (normal A : Set (Ambient A)) ≤
    lower A hA U := by
  rw [centralizer_eq A hA]
  exact Subgroup.ker_le_comap (projection A hA) U

/-- The source equation A=SU is written as its literal product factorisation. -/
theorem geometry
    (hfactor : ∀ a : A, ∃ s : innerSubgroup A hA, ∃ u : U, a = (s : A) * (u : A))
    (hproper : innerSubgroup A hA ⊓ U < innerSubgroup A hA) :
    MatchedPairGeometry (normal A) (lower A hA U) where
  normal := inferInstance
  centralizer_le := centralizer_le A hA U
  factor x := by
    obtain ⟨s, u, he⟩ := hfactor (projection A hA x)
    obtain ⟨n, hn⟩ := normalMap_surjective A hA s
    have hn' : projection A hA n = (s : A) := congrArg Subtype.val hn
    have hu : (n : Ambient A)⁻¹ * x ∈ lower A hA U := by
      change projection A hA ((n : Ambient A)⁻¹ * x) ∈ U
      rw [map_mul, map_inv, hn', he, inv_mul_cancel_left]
      exact u.property
    exact ⟨n, ⟨(n : Ambient A)⁻¹ * x, hu⟩, by simp⟩
  lower_proper := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    apply ne_of_lt hproper
    apply inf_eq_left.mpr
    intro s hs
    obtain ⟨n, hn⟩ := normalMap_surjective A hA ⟨s, hs⟩
    have hu : projection A hA n ∈ U := (inf_eq_left.mp he) n.property
    have hn' : projection A hA n = s := congrArg Subtype.val hn
    rwa [hn'] at hu

end Feit.CentralInflationSupplementR11
