import Feit.CharacterHom
import Feit.SchurScalar
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Character multiplicities and the isotypic evaluation problem

The character hypothesis is an equality of actual trace functions. The first
results identify the intertwining-space dimension and show that every simple
constituent of the target has the prescribed irreducible type.
-/

noncomputable section

open scoped TensorProduct

namespace Feit

/-- Recover the original group-algebra module after passing to its associated
representation. This keeps the scalar structures explicit. -/
def ofModuleAsModuleEquiv {G M : Type*} [Monoid G] [AddCommGroup M]
    [Module (MonoidAlgebra ℂ G) M] :
    (Representation.ofModule (k := ℂ) (G := G) M).asModule ≃ₗ[MonoidAlgebra ℂ G] M where
  __ := (Representation.ofModule (k := ℂ) (G := G) M).asModuleEquiv.toAddEquiv.trans
    (RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) M)
  map_smul' r x := Representation.smul_ofModule_asModule M r x

/-- The inclusion of a genuine group-algebra submodule, as an intertwiner of
ordinary representations. -/
def submoduleIntertwiner {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (m : Submodule (MonoidAlgebra ℂ G) σ.asModule) :
    Representation.IntertwiningMap
      (Representation.ofModule (k := ℂ) (G := G) m) σ where
  toLinearMap :=
    { toFun := fun x => σ.asModuleEquiv
        (m.subtype (RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m x))
      map_add' x y := by simp
      map_smul' a x := by
        simp [Representation.asModuleEquiv]
        rfl }
  isIntertwining' g := by
    ext x
    change σ.asModuleEquiv (m.subtype (RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m
      (Representation.ofModule m g x))) =
      σ g (σ.asModuleEquiv (m.subtype (RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m x)))
    rw [← (Representation.ofModule (k := ℂ) (G := G) m).asAlgebraHom_of g,
      Representation.ofModule_asAlgebraHom_apply_apply]
    simp [Representation.asAlgebraHom_of, Representation.asModuleEquiv]
    rfl

theorem submoduleIntertwiner_injective {G W : Type*} [Group G]
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W)
    (m : Submodule (MonoidAlgebra ℂ G) σ.asModule) :
    Function.Injective (submoduleIntertwiner σ m) :=
  σ.asModuleEquiv.injective.comp
    (m.subtype_injective.comp (RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m).injective)

variable {G V W U : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- The multiplicity in an actual character identity is the dimension of
the space of equivariant maps from the irreducible representation. -/
theorem finrank_intertwining_of_character_multiple
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (e : ℕ)
    (hchar : σ.character = fun g => (e : ℂ) * ρ.character g) :
    Module.finrank ℂ (Representation.IntertwiningMap ρ σ) = e := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcross := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  have hself := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one] at hself
  have hcast : (Module.finrank ℂ (Representation.IntertwiningMap ρ σ) : ℂ) = e := by
    calc
      _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, σ.character g * ρ.character g⁻¹ :=
        hcross.symm
      _ = (e : ℂ) * ((Nat.card G : ℂ)⁻¹ *
          ∑ g : G, ρ.character g * ρ.character g⁻¹) := by
        simp_rw [hchar, mul_assoc, ← Finset.mul_sum]
        ring
      _ = e := by rw [hself]; ring
  exact_mod_cast hcast

/-- A simple representation mapping nontrivially into a representation with
character `e` times `ρ.character` is equivalent to `ρ`. -/
theorem simple_constituent_equiv_of_character_multiple
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (τ : Representation ℂ G U)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible τ]
    (e : ℕ) (hchar : σ.character = fun g => (e : ℂ) * ρ.character g)
    (f : Representation.IntertwiningMap τ σ) (hf : f ≠ 0) :
    Nonempty (Representation.Equiv τ ρ) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  by_contra hnot
  have horth := Representation.char_orthonormal ρ τ
  simp only [hnot, ↓reduceIte, Nat.cast_zero] at horth
  have hcross := Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ σ
  have hzero : (Module.finrank ℂ (Representation.IntertwiningMap τ σ) : ℂ) = 0 := by
    calc
      _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, σ.character g * τ.character g⁻¹ :=
        hcross.symm
      _ = (e : ℂ) * ((Nat.card G : ℂ)⁻¹ *
          ∑ g : G, ρ.character g * τ.character g⁻¹) := by
        simp_rw [hchar, mul_assoc, ← Finset.mul_sum]
        ring
      _ = 0 := by rw [horth]; ring
  have hz : Module.finrank ℂ (Representation.IntertwiningMap τ σ) = 0 := by
    exact_mod_cast hzero
  have hp : 0 < Module.finrank ℂ (Representation.IntertwiningMap τ σ) :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ⟨f, hf⟩
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The character-multiple hypothesis forces every actual simple submodule of
the target to have the given irreducible module type. -/
theorem isIsotypicOfType_of_character_multiple
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (e : ℕ)
    (hchar : σ.character = fun g => (e : ℂ) * ρ.character g) :
    IsIsotypicOfType (MonoidAlgebra ℂ G) σ.asModule ρ.asModule := by
  intro m hm
  letI : Module ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    RestrictScalars.module ℂ (MonoidAlgebra ℂ G) m
  let τ := Representation.ofModule (k := ℂ) (G := G) m
  let f := submoduleIntertwiner σ m
  have hinj : Function.Injective f := submoduleIntertwiner_injective σ m
  letI : FiniteDimensional ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    Module.Finite.of_injective f.toLinearMap hinj
  letI : Representation.IsIrreducible τ :=
    (Representation.isSimpleModule_iff_irreducible_ofModule m).mp hm
  have hf : f ≠ 0 := by
    haveI : Nontrivial m := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) m
    obtain ⟨x, hx⟩ := exists_ne (0 : m)
    intro hf
    have hfx : f ((RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m).symm x) = f 0 := by
      rw [hf]
      rfl
    have hx0 := hinj hfx
    apply hx
    simpa using congrArg (RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) m) hx0
  obtain ⟨E⟩ := simple_constituent_equiv_of_character_multiple ρ σ τ e hchar f hf
  exact ⟨(ofModuleAsModuleEquiv (G := G) (M := m)).symm.trans
    (LinearEquiv.ofBijective
      (Representation.IntertwiningMap.equivLinearMapAsModule τ ρ E.toIntertwiningMap)
      E.bijective)⟩

/-- A representation with character `e` times an irreducible character is
actually isomorphic, as a group-algebra module, to `e` copies of that module. -/
theorem nonempty_moduleEquiv_copies_of_character_multiple
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (e : ℕ)
    (hchar : σ.character = fun g => (e : ℂ) * ρ.character g) :
    Nonempty (σ.asModule ≃ₗ[MonoidAlgebra ℂ G] (Fin e → ρ.asModule)) := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  letI : Module.Finite (MonoidAlgebra ℂ G) σ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ (MonoidAlgebra ℂ G) σ.asModule
  obtain ⟨n, ⟨E⟩⟩ := (isIsotypicOfType_of_character_multiple ρ σ e hchar).linearEquiv_fun
  have hdimE : Module.finrank ℂ σ.asModule = n * Module.finrank ℂ ρ.asModule := by
    simpa [Module.finrank_pi_fintype] using (E.restrictScalars ℂ).finrank_eq
  have hdim : Module.finrank ℂ σ.asModule = e * Module.finrank ℂ ρ.asModule := by
    rw [σ.asModuleEquiv.finrank_eq, ρ.asModuleEquiv.finrank_eq]
    have h := congrFun hchar 1
    simp only [Representation.char_one] at h
    exact_mod_cast h
  have hpos : 0 < Module.finrank ℂ ρ.asModule := by
    haveI : Nontrivial ρ.asModule :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    exact Module.finrank_pos
  have hne : n = e := Nat.eq_of_mul_eq_mul_right hpos (hdimE.symm.trans hdim)
  subst n
  exact ⟨E⟩

/-- The literal evaluation map on equivariant maps and vectors. -/
def isotypicEvaluation (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Representation.IntertwiningMap ρ σ ⊗[ℂ] V →ₗ[ℂ] W :=
  TensorProduct.lift (Representation.IntertwiningMap.toLinearMapl (ρ := ρ) (σ := σ))

@[simp]
theorem isotypicEvaluation_tmul (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (f : Representation.IntertwiningMap ρ σ) (v : V) :
    isotypicEvaluation ρ σ (TensorProduct.tmul ℂ f v) = f v := rfl

/-- The evaluation map is onto when the actual character is a multiple of the
source irreducible character. The proof constructs preimages from the checked
module decomposition into copies. -/
theorem isotypicEvaluation_surjective_of_character_multiple
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (e : ℕ)
    (hchar : σ.character = fun g => (e : ℂ) * ρ.character g) :
    Function.Surjective (isotypicEvaluation ρ σ) := by
  classical
  obtain ⟨E⟩ := nonempty_moduleEquiv_copies_of_character_multiple ρ σ e hchar
  let f (i : Fin e) : Representation.IntertwiningMap ρ σ :=
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm
      (E.symm.toLinearMap.comp (LinearMap.single (MonoidAlgebra ℂ G)
        (fun _ : Fin e => ρ.asModule) i))
  have hf (i : Fin e) (v : V) : f i v =
      σ.asModuleEquiv (E.symm (Pi.single i (ρ.asModuleEquiv.symm v))) := rfl
  intro w
  let u : Fin e → ρ.asModule := E (σ.asModuleEquiv.symm w)
  refine ⟨∑ i : Fin e, TensorProduct.tmul ℂ (f i) (ρ.asModuleEquiv (u i)), ?_⟩
  simp only [map_sum, isotypicEvaluation_tmul, hf, LinearEquiv.symm_apply_apply]
  rw [← map_sum, ← map_sum, LinearMap.sum_single_apply]
  simpa only [u, LinearEquiv.symm_apply_apply] using σ.asModuleEquiv.apply_symm_apply w

/-- The isotypic evaluation map is bijective; no bijectivity premise is used. -/
theorem isotypicEvaluation_bijective_of_character_multiple
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (e : ℕ)
    (hchar : σ.character = fun g => (e : ℂ) * ρ.character g) :
    Function.Bijective (isotypicEvaluation ρ σ) := by
  have hsurj := isotypicEvaluation_surjective_of_character_multiple ρ σ e hchar
  have hdim : Module.finrank ℂ (Representation.IntertwiningMap ρ σ ⊗[ℂ] V) =
      Module.finrank ℂ W := by
    rw [Module.finrank_tensorProduct, finrank_intertwining_of_character_multiple ρ σ e hchar]
    have h := congrFun hchar 1
    simp only [Representation.char_one] at h
    exact_mod_cast h.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

/-- Evaluation commutes with the normal-group action, with the multiplicity
space carrying the trivial action. -/
def isotypicEvaluationIntertwiner (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Representation.IntertwiningMap
      (Representation.tprod
        (Representation.trivial ℂ G (Representation.IntertwiningMap ρ σ)) ρ) σ where
  toLinearMap := isotypicEvaluation ρ σ
  isIntertwining' g := by
    ext f v
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      Representation.trivial_apply, isotypicEvaluation_tmul]
    exact Representation.IntertwiningMap.isIntertwining ρ σ f g v

/-- The actual equivariant evaluation equivalence for an isotypic ordinary
representation. Its underlying map sends `f ⊗ v` to `f v`. -/
def isotypicEvaluationEquiv (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] (e : ℕ)
    (hchar : σ.character = fun g => (e : ℂ) * ρ.character g) :
    Representation.Equiv
      (Representation.tprod
        (Representation.trivial ℂ G (Representation.IntertwiningMap ρ σ)) ρ) σ :=
  (isotypicEvaluationIntertwiner ρ σ).ofBijective
    (isotypicEvaluation_bijective_of_character_multiple ρ σ e hchar)

end Feit
