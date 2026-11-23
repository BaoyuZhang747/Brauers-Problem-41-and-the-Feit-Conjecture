import Feit.LatticeGroupAutomorphism
import Feit.IntegralBasicSetDetector

/-! The actual integer matrix of lattice-reduction coefficients defines an
equivariant linear map for a family transported by actual fraction-field
representation equivalences. Matrix covariance and linear-map equivariance
are conclusions; invertibility or the integral basic-set theorem is not asserted. -/

noncomputable section
namespace Feit.IntegralDecompositionCovariance

open SimpleRepresentationClasses
open scoped BigOperators

universe u
variable {O F k G I P : Type u} [CommRing O] [IsDomain O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G] [Finite G]
  [Fintype I] [Group P] [MulAction P I]
  (V : I → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module O (V i)]
  [∀ i, Module F (V i)] [∀ i, IsScalarTower O F (V i)]
  [∀ i, FiniteDimensional F (V i)]
  (ρ : ∀ i, Representation F G (V i))

/-- The entries are literal Jordan–Hölder counts of proved actual lattice reductions. -/
def coefficientMatrix (O k : Type u) [CommRing O] [Field k]
    [Algebra O F] [Algebra O k] [∀ i, Module O (V i)]
    [∀ i, IsScalarTower O F (V i)] : I → Class k G → ℤ :=
  fun i c => decompositionWeight O k (ρ i) c

/-- The integer decomposition map, without a claim that it is an isomorphism. -/
def decompositionMap (O k : Type u) [CommRing O] [Field k]
    [Algebra O F] [Algebra O k] [∀ i, Module O (V i)]
    [∀ i, IsScalarTower O F (V i)] : (I → ℤ) →ₗ[ℤ] (Class k G → ℤ) where
  toFun f c := ∑ i, f i * coefficientMatrix V ρ O k i c
  map_add' f g := by ext c; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a f := by ext c; simp [Finset.mul_sum, mul_assoc]

variable (a : P →* MulAut G)

omit [Fintype I] in
theorem coefficientMatrix_covariant
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (e : ∀ p i, Representation.Equiv (pull (a p) (ρ i)) (ρ (p • i)))
    (p : P) (i : I) (c : Class k G) :
    coefficientMatrix V ρ O k (p • i) (automorphism (a p) c) = coefficientMatrix V ρ O k i c := by
  exact congrArg (fun n : ℕ => (n : ℤ))
    (decompositionWeight_pull_equiv system h (a p) (e p i) c)

/-- Equivariance of the actual integral decomposition map follows from actual
fraction-field transport and the narrow lattice-independence input. -/
theorem decompositionMap_equivariant
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (e : ∀ p i, Representation.Equiv (pull (a p) (ρ i)) (ρ (p • i)))
    (p : P) (f : I → ℤ) :
    letI := MulAction.compHom (Class k G) a
    decompositionMap V ρ O k (IntegralBasicSetDetector.permute p f) =
      IntegralBasicSetDetector.permute p (decompositionMap V ρ O k f) := by
  let := MulAction.compHom (Class k G) a
  ext c
  change (∑ i, f (p⁻¹ • i) * coefficientMatrix V ρ O k i c) =
    ∑ i, f i * coefficientMatrix V ρ O k i (p⁻¹ • c)
  calc
    (∑ i, f (p⁻¹ • i) * coefficientMatrix V ρ O k i c) =
        ∑ i, f (p⁻¹ • (p • i)) * coefficientMatrix V ρ O k (p • i) c :=
      (Equiv.sum_comp (MulAction.toPerm p)
        (fun i => f (p⁻¹ • i) * coefficientMatrix V ρ O k i c)).symm
    _ = ∑ i, f i * coefficientMatrix V ρ O k i (p⁻¹ • c) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [inv_smul_smul]
      have hc := coefficientMatrix_covariant V ρ a system h e p i (p⁻¹ • c)
      change coefficientMatrix V ρ O k (p • i) (p • (p⁻¹ • c)) = _ at hc
      simpa only [smul_inv_smul] using congrArg (fun z => f i * z) hc

variable {C : Type u} [MulAction P C]

/-- Restrict the actual decomposition columns to a prescribed family of simple
classes, such as the literal class subtype belonging to a stable block union. -/
def selectedDecompositionMap (classes : C → Class k G) :
    (I → ℤ) →ₗ[ℤ] (C → ℤ) where
  toFun f c := decompositionMap V ρ O k f (classes c)
  map_add' f g := by ext c; exact congrFun (map_add (decompositionMap V ρ O k) f g) (classes c)
  map_smul' r f := by ext c; exact congrFun (map_smul (decompositionMap V ρ O k) r f) (classes c)

/-- Stable actual column classes inherit covariance; no decomposition-map
equivariance is supplied as a premise. -/
theorem selectedDecompositionMap_equivariant
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (e : ∀ p i, Representation.Equiv (pull (a p) (ρ i)) (ρ (p • i)))
    (classes : C → Class k G)
    (hc : ∀ p c, classes (p • c) = automorphism (a p) (classes c))
    (p : P) (f : I → ℤ) :
    selectedDecompositionMap (O := O) V ρ classes (IntegralBasicSetDetector.permute p f) =
      IntegralBasicSetDetector.permute p (selectedDecompositionMap (O := O) V ρ classes f) := by
  let := MulAction.compHom (Class k G) a
  ext c
  have he := congrFun (decompositionMap_equivariant V ρ a system h e p f) (classes c)
  change decompositionMap V ρ O k (IntegralBasicSetDetector.permute p f) (classes c) =
    decompositionMap V ρ O k f (classes (p⁻¹ • c))
  rw [he]
  change decompositionMap V ρ O k f (automorphism (a p⁻¹) (classes c)) = _
  rw [hc]

omit [IsDomain O] in
theorem selectedDecompositionMap_single [DecidableEq I]
    (classes : C → Class k G) (i : I) (c : C) :
    selectedDecompositionMap (O := O) V ρ classes (Pi.single i (1 : ℤ)) c =
      coefficientMatrix V ρ O k i (classes c) := by
  classical
  change (∑ j, (Pi.single i (1 : ℤ) : I → ℤ) j * coefficientMatrix V ρ O k j (classes c)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end Feit.IntegralDecompositionCovariance
