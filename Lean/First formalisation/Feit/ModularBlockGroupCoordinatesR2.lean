import Feit.ModularBlockUnion
import Feit.IntegralFunctionBasisCoordinates

/-! Actual blocks, simple classes and Brauer functions under a group isomorphism.
The forward group-algebra basis map corresponds to inverse pullback of the
representation. Both groups use the same coefficient and residue maps; their
prime-regular exponents agree by the actual group isomorphism. No block labels,
character equality, or transported basic-set assertion is postulated. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.SimpleRepresentationClasses
open Representation
universe u
variable {K G H V W : Type u} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def pullGroup (e : G ≃* H) (ρ : Representation K G V) : Representation K H V :=
  ρ.comp e.symm.toMonoidHom

instance (e : G ≃* H) (ρ : Representation K G V) [IsIrreducible ρ] :
    IsIrreducible (pullGroup e ρ) :=
  (isIrreducible_comp_iff_of_surjective ρ e.symm.toMonoidHom e.symm.surjective).mpr
    inferInstance

def pullGroupEquiv (e : G ≃* H) {ρ : Representation K G V} {τ : Representation K G W}
    (f : Equiv ρ τ) : Equiv (pullGroup e ρ) (pullGroup e τ) where
  toLinearEquiv := f.toLinearEquiv
  isIntertwining' g := f.isIntertwining' (e.symm g)

@[simp] theorem pullGroup_symm (e : G ≃* H) (ρ : Representation K G V) :
    pullGroup e.symm (pullGroup e ρ) = ρ := by
  ext g v
  simp [pullGroup]

variable [Finite G] [Finite H]

def groupClass (e : G ≃* H) (c : Class K G) : Class K H :=
  classOf (pullGroup e (representation K G c))

def groupClassRepresentationEquiv (e : G ≃* H) (c : Class K G) :
    Equiv (representation K H (groupClass e c)) (pullGroup e (representation K G c)) :=
  (equivClassOf _).symm

@[simp] theorem groupClass_symm (e : G ≃* H) (c : Class K G) :
    groupClass e.symm (groupClass e c) = c := by
  have h := classOf_eq_of_equiv _ _
    (pullGroupEquiv e.symm (groupClassRepresentationEquiv e c))
  simpa only [groupClass, pullGroup_symm, classOf_representation] using h

def groupClassEquiv (e : G ≃* H) : Class K G ≃ Class K H where
  toFun := groupClass e
  invFun := groupClass e.symm
  left_inv := groupClass_symm e
  right_inv := groupClass_symm e.symm

end Feit.SimpleRepresentationClasses

namespace Feit.ModularBlocks
open SimpleRepresentationClasses
universe u
variable {K G H V : Type u} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V]

def blockGroupEquiv (e : G ≃* H) : Block K G ≃ Block K H where
  toFun b := ⟨MonoidAlgebra.mapDomainRingEquiv K e b.val,
    b.property.mapRingEquiv (MonoidAlgebra.mapDomainRingEquiv K e)⟩
  invFun b := ⟨MonoidAlgebra.mapDomainRingEquiv K e.symm b.val,
    b.property.mapRingEquiv (MonoidAlgebra.mapDomainRingEquiv K e.symm)⟩
  left_inv b := Subtype.ext ((MonoidAlgebra.mapDomainRingEquiv K e).symm_apply_apply b.val)
  right_inv b := Subtype.ext ((MonoidAlgebra.mapDomainRingEquiv K e).apply_symm_apply b.val)

theorem pullGroup_asAlgebraHom_map (e : G ≃* H) (ρ : Representation K G V)
    (x : MonoidAlgebra K G) :
    (pullGroup e ρ).asAlgebraHom (MonoidAlgebra.mapDomainRingEquiv K e x) =
      ρ.asAlgebraHom x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g r => simp [Representation.asAlgebraHom_single, pullGroup]

theorem supports_pullGroup (e : G ≃* H) (b : Block K G)
    (ρ : Representation K G V) (h : Supports b ρ) :
    Supports (blockGroupEquiv e b) (pullGroup e ρ) := by
  intro v
  apply (pullGroup e ρ).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul]
  change (pullGroup e ρ).asAlgebraHom (MonoidAlgebra.mapDomainRingEquiv K e b.val)
    ((pullGroup e ρ).asModuleEquiv v) = _
  rw [pullGroup_asAlgebraHom_map]
  let w : ρ.asModule := ρ.asModuleEquiv.symm ((pullGroup e ρ).asModuleEquiv v)
  have hw := congrArg ρ.asModuleEquiv (h w)
  simpa only [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, w] using hw

theorem supports_pullGroup_iff (e : G ≃* H) (b : Block K G)
    (ρ : Representation K G V) :
    Supports (blockGroupEquiv e b) (pullGroup e ρ) ↔ Supports b ρ := by
  constructor
  · intro h
    have hh := supports_pullGroup e.symm _ _ h
    change Supports ((blockGroupEquiv e).symm (blockGroupEquiv e b))
      (pullGroup e.symm (pullGroup e ρ)) at hh
    simpa only [Equiv.symm_apply_apply, pullGroup_symm] using hh
  · exact supports_pullGroup e b ρ

variable [Finite G] [Finite H]

theorem supports_groupClass_iff (e : G ≃* H) (b : Block K G) (c : Class K G) :
    Supports (blockGroupEquiv e b) (representation K H (groupClass e c)) ↔
      Supports b (representation K G c) := by
  constructor
  · intro h
    exact (supports_pullGroup_iff e b _).mp
      (supports_equiv _ (groupClassRepresentationEquiv e c) h)
  · intro h
    exact supports_equiv _ (groupClassRepresentationEquiv e c).symm
      (supports_pullGroup e b _ h)

theorem classes_group_image (e : G ≃* H) (U : Set (Block K G)) :
    classes (blockGroupEquiv e '' U) = groupClassEquiv e '' classes U := by
  ext c
  obtain ⟨d, rfl⟩ := (groupClassEquiv (K := K) e).surjective c
  constructor
  · rintro ⟨b, ⟨b', hb', rfl⟩, hb⟩
    exact ⟨d, ⟨b', hb', (supports_groupClass_iff e b' d).mp hb⟩, rfl⟩
  · rintro ⟨d', ⟨b, hb, hd⟩, he⟩
    have hde : d' = d := (groupClassEquiv e).injective he
    subst d'
    exact ⟨blockGroupEquiv e b, ⟨b, hb, rfl⟩, (supports_groupClass_iff e b d).mpr hd⟩

omit [Finite G] [Finite H] in
theorem blockGroupEquiv_mapBlock (e : G ≃* H) (a : MulAut G) (b : MulAut H)
    (hab : ∀ g, e (a g) = b (e g)) (z : Block K G) :
    blockGroupEquiv e (mapBlock a z) = mapBlock b (blockGroupEquiv e z) := by
  apply Subtype.ext
  change MonoidAlgebra.mapDomainRingEquiv K e (MonoidAlgebra.mapDomainRingEquiv K a z.val) =
    MonoidAlgebra.mapDomainRingEquiv K b (MonoidAlgebra.mapDomainRingEquiv K e z.val)
  induction z.val using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g r => simp [hab]

omit [Finite G] [Finite H] in
theorem blockUnion_group_image_stable {P : Type*} [Group P]
    (e : G ≃* H) (a : P →* MulAut G) (b : P →* MulAut H)
    (hab : ∀ t g, e (a t g) = b t (e g))
    (U : Set (Block K G)) (hU : ∀ t, ∀ z ∈ U, mapBlock (a t) z ∈ U) :
    ∀ t, ∀ z ∈ blockGroupEquiv e '' U, mapBlock (b t) z ∈ blockGroupEquiv e '' U := by
  rintro t z ⟨w, hw, rfl⟩
  exact ⟨mapBlock (a t) w, hU t w hw, blockGroupEquiv_mapBlock e (a t) (b t) (hab t) w⟩

end Feit.ModularBlocks

namespace Feit.ResidueBrauerCharacter
open SimpleRepresentationClasses
universe u
variable {p : ℕ} {O E K G H : Type u}
  [CommRing O] [Field E] [Field K] [Algebra O E] [Algebra O K]
  [Group G] [Group H] [Finite G] [Finite H]

theorem primeRegularExponent_groupEquiv (e : G ≃* H) :
    primeRegularExponent p G = primeRegularExponent p H := by
  unfold primeRegularExponent
  rw [Nat.card_congr e.toEquiv]

theorem rootLift_groupEquiv (e : G ≃* H)
    (rG : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (rH : CompatibleResidueRootLift O E (primeRegularExponent p H)) : rG.lift = rH.lift := by
  have h := primeRegularExponent_groupEquiv (p := p) e
  generalize primeRegularExponent p G = n at rG h
  generalize primeRegularExponent p H = m at rH h
  subst m
  rfl

theorem character_groupClass_apply (e : G ≃* H)
    (rG : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (rH : CompatibleResidueRootLift O E (primeRegularExponent p H))
    (c : Class E G) (g : PrimeRegularElement (G := G) p) :
    character (K := K) rH (representation E H (groupClass e c)) (primeRegularGroupEquiv p e g) =
      character rG (representation E G c) g := by
  rw [character_equiv rH (groupClassRepresentationEquiv e c)]
  change algebraMap O K
    (((representation E G c) (e.symm (e g.val))).charpoly.roots.map rH.lift).sum =
      algebraMap O K (((representation E G c) g.val).charpoly.roots.map rG.lift).sum
  rw [e.symm_apply_apply]
  rw [rootLift_groupEquiv e rG rH]

end Feit.ResidueBrauerCharacter

namespace Feit.ModularBlocks
open SimpleRepresentationClasses ResidueBrauerCharacter
universe u
variable {p : ℕ} {O E K G H : Type u}
  [CommRing O] [Field E] [Field K] [Algebra O E] [Algebra O K]
  [IsAlgClosed E] [CharP E p] [CharZero K]
  [Group G] [Group H] [Finite G] [Finite H]

theorem brauerFunctions_group_range (hp : p.Prime) (e : G ≃* H)
    (rG : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (rH : CompatibleResidueRootLift O E (primeRegularExponent p H))
    (U : Set (Block E G)) :
    Set.range (fun χ : brauerFunctions (K := K) hp rH (blockGroupEquiv e '' U) =>
      fun g => χ.val.val (primeRegularGroupEquiv p e g)) =
      Set.range (fun χ : brauerFunctions (K := K) hp rG U => χ.val.val) := by
  ext f
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨c, hc, hχ⟩ := χ.property
    rw [classes_group_image] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    refine ⟨⟨ofClass hp rG d, ⟨d, hd, rfl⟩⟩, ?_⟩
    funext g
    have hh := congrFun (congrArg Subtype.val hχ) (primeRegularGroupEquiv p e g)
    exact (character_groupClass_apply e rG rH d g).symm.trans hh
  · rintro ⟨χ, rfl⟩
    obtain ⟨c, hc, hχ⟩ := χ.property
    have hc' : groupClass e c ∈ classes (blockGroupEquiv e '' U) := by
      rw [classes_group_image]
      exact ⟨c, hc, rfl⟩
    refine ⟨⟨ofClass hp rH (groupClass e c), ⟨groupClass e c, hc', rfl⟩⟩, ?_⟩
    funext g
    exact (character_groupClass_apply e rG rH c g).trans
      (congrFun (congrArg Subtype.val hχ) g)

end Feit.ModularBlocks
