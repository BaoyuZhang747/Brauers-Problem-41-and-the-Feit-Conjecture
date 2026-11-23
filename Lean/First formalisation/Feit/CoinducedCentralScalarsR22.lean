import Feit.SchurScalar
import Feit.CoinductionSupport
import Feit.RepresentationHomBaseChangeR2

/-! A scalar is derived from the absolutely irreducible inducing module,
then propagated through its literal coinduction, an injective constituent
map, and the fixed scalar-extension coordinates. The common group here is
the original central subgroup intersected with the Levi, not the full
centralizer in a larger cyclic ambient group. -/
noncomputable section
open scoped Classical TensorProduct

namespace Feit.CoinducedCentralScalarsR22

section Source
variable {K H ι : Type*} [Field K] [Group H]
  [Fintype ι] [DecidableEq ι]
  (embedding : K →+* ℂ) (rho : Representation K H (ι → K))
  [Representation.IsIrreducible (coordinateScalarExtension embedding rho)]

include embedding rho in
theorem nonempty_index : Nonempty ι := by
  let rhoC := coordinateScalarExtension embedding rho
  letI : Nontrivial rhoC.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) rhoC.asModule
  letI : Nontrivial (ι → ℂ) := rhoC.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (ι → ℂ)
  by_contra h
  exact hfg (funext fun i => False.elim (h ⟨i⟩))

variable [Nonempty ι]

include embedding in
theorem exists_scalar (z : Subgroup.center H) :
    ∃ a : Kˣ, rho z.val = (a : K) • (1 : Module.End K (ι → K)) := by
  let rhoC := coordinateScalarExtension embedding rho
  obtain ⟨c, hc⟩ := scalar_linearMap_of_commutes rhoC (rhoC z.val) (by
    intro h
    change rhoC z.val * rhoC h = rhoC h * rhoC z.val
    rw [← map_mul, ← map_mul]
    exact congrArg rhoC ((Subgroup.mem_center_iff.mp z.property h).symm))
  let i0 : ι := Classical.choice inferInstance
  let a : K := LinearMap.toMatrix' (rho z.val) i0 i0
  have hmat := congrArg LinearMap.toMatrix' hc
  have ha : embedding a = c := by
    simpa only [rhoC, toMatrix_coordinateScalarExtension,
      map_smul, LinearMap.toMatrix'_one, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] using
        congrArg (fun M : Matrix ι ι ℂ => M i0 i0) hmat
  have hs : rho z.val = a • (1 : Module.End K (ι → K)) := by
    apply LinearMap.toMatrix'.injective
    ext i j
    apply embedding.injective
    have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) hmat
    simp only [rhoC, toMatrix_coordinateScalarExtension, map_smul,
      LinearMap.toMatrix'_one, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij
    simpa only [map_smul, LinearMap.toMatrix'_one, Matrix.smul_apply,
      smul_eq_mul, map_mul, Matrix.one_apply, apply_ite, map_one, map_zero, ha] using hij
  have ha0 : a ≠ 0 := by
    intro hzero
    have hz : rho z.val = 0 := by simpa [hzero] using hs
    exact (rho.asGroupHom z.val).ne_zero hz
  exact ⟨Units.mk0 a ha0, hs⟩

def scalar (z : Subgroup.center H) : Kˣ :=
  Classical.choose (exists_scalar embedding rho z)

theorem scalar_spec (z : Subgroup.center H) :
    rho z.val = (scalar embedding rho z : K) • (1 : Module.End K (ι → K)) :=
  Classical.choose_spec (exists_scalar embedding rho z)

theorem scalar_unique (z : Subgroup.center H) (a : Kˣ)
    (ha : rho z.val = (a : K) • (1 : Module.End K (ι → K))) :
    scalar embedding rho z = a := by
  apply Units.ext
  let i0 : ι := Classical.choice inferInstance
  have he := congrArg (fun T : Module.End K (ι → K) => T (fun _ => 1) i0)
    ((scalar_spec embedding rho z).symm.trans ha)
  simpa using he

def character : Subgroup.center H →* Kˣ where
  toFun := scalar embedding rho
  map_one' := scalar_unique embedding rho 1 1 (by simp)
  map_mul' z w := scalar_unique embedding rho (z * w)
    (scalar embedding rho z * scalar embedding rho w) (by
      change rho (z.val * w.val) = _
      rw [map_mul, scalar_spec embedding rho z, scalar_spec embedding rho w]
      simp [smul_smul, mul_comm])

theorem character_spec (z : Subgroup.center H) :
    rho z.val = (character embedding rho z : K) • (1 : Module.End K (ι → K)) :=
  scalar_spec embedding rho z

end Source

section Coinduction
variable {K G ι : Type*} [Field K] [Group G]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (embedding : K →+* ℂ) (P L : Subgroup G) (hLP : L ≤ P)
  (projection : P →* L)
  (hprojection : ∀ l : L, projection (Subgroup.inclusion hLP l) = l)
  (rho : Representation K L (ι → K))
  [Representation.IsIrreducible (coordinateScalarExtension embedding rho)]

def centerIntoLevi : (Subgroup.center G ⊓ L : Subgroup G) →* Subgroup.center L where
  toFun z := ⟨⟨z.val, z.property.2⟩, by
    apply Subgroup.mem_center_iff.mpr
    intro l
    exact Subtype.ext (Subgroup.mem_center_iff.mp z.property.1 l.val)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def commonCharacter : (Subgroup.center G ⊓ L : Subgroup G) →* Kˣ :=
  (character embedding rho).comp (centerIntoLevi L)

theorem source_scalar (z : (Subgroup.center G ⊓ L : Subgroup G)) :
    rho ⟨z.val, z.property.2⟩ =
      (commonCharacter embedding L rho z : K) • (1 : Module.End K (ι → K)) :=
  character_spec embedding rho (centerIntoLevi L z)

include hprojection in
theorem coind_scalar (z : (Subgroup.center G ⊓ L : Subgroup G)) :
    Representation.coind P.subtype (rho.comp projection) z.val =
      (commonCharacter embedding L rho z : K) •
        (1 : Module.End K (Representation.coindV P.subtype (rho.comp projection))) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change f.val (x * z.val) = (commonCharacter embedding L rho z : K) • f.val x
  have hf := f.property (Subgroup.inclusion hLP ⟨z.val, z.property.2⟩) x
  change f.val (z.val * x) =
    rho (projection (Subgroup.inclusion hLP ⟨z.val, z.property.2⟩)) (f.val x) at hf
  rw [hprojection, source_scalar embedding L rho z] at hf
  simpa only [Subgroup.mem_center_iff.mp z.property.1 x,
    LinearMap.smul_apply, Module.End.one_apply] using hf

end Coinduction

section Transport
variable {K G V W : Type*} [Field K] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {rho : Representation K G V} {tau : Representation K G W}

theorem scalar_of_injective_intertwiner
    (f : Representation.IntertwiningMap tau rho) (hf : Function.Injective f)
    (g : G) (a : K) (hscalar : rho g = a • (1 : Module.End K V)) :
    tau g = a • (1 : Module.End K W) := by
  apply LinearMap.ext
  intro v
  apply hf
  rw [f.isIntertwining, hscalar]
  simp

theorem scalar_of_equiv (e : Representation.Equiv tau rho)
    (g : G) (a : K) (hscalar : rho g = a • (1 : Module.End K V)) :
    tau g = a • (1 : Module.End K W) :=
  scalar_of_injective_intertwiner e.toIntertwiningMap e.injective g a hscalar

variable (F : Type*) [Field F] [Algebra K F]

theorem baseChange_scalar (g : G) (a : K)
    (hscalar : rho g = a • (1 : Module.End K V)) :
    IntegralReduction.baseChange (k := F) rho g =
      algebraMap K F a • (1 : Module.End F (F ⊗[K] V)) := by
  apply LinearMap.ext
  intro v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul b v =>
    simp only [IntegralReduction.baseChange_tmul, hscalar, LinearMap.smul_apply,
      Module.End.one_apply]
    rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]

variable [FiniteDimensional K V]

theorem coordinates_scalar (g : G) (a : K)
    (hscalar : rho g = a • (1 : Module.End K V)) :
    RepresentationHomBaseChangeR2.coordinates rho g =
      a • (1 : Module.End K (Fin (Module.finrank K V) → K)) :=
  scalar_of_equiv (RepresentationHomBaseChangeR2.coordinateEquiv rho).symm g a hscalar

end Transport
end Feit.CoinducedCentralScalarsR22
