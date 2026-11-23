import Feit.IrrGaloisActions
import Feit.VirtualDeterminant

/-!
# Cyclotomic coefficient Galois action and virtual determinants

Determinants are computed on actual coefficient representations. Entrywise
scalar extension maps the determinant entrywise, and an actual complex
equivalence identifies it with the prescribed irreducible determinant.
The integral character lattice inherits the literal coefficient Galois
action. All uses of cyclotomic realization retain the explicit published
Brauer input; no automorphism of all complex numbers is chosen.
-/

noncomputable section
open scoped Classical BigOperators
namespace Feit

section Determinants

variable {K L G m : Type*} [Field K] [Field L] [Group G]
  [Fintype m] [DecidableEq m]

/-- The actual coefficient-field determinant line. -/
def coefficientDeterminant (R : Representation K G (m → K)) : G →* Kˣ :=
  (Units.map (LinearMap.det : Module.End K (m → K) →* K)).comp R.asGroupHom

omit [Fintype m] [DecidableEq m] in
@[simp] theorem coefficientDeterminant_coe (R : Representation K G (m → K)) (g : G) :
    (coefficientDeterminant R g : K) = LinearMap.det (R g) := rfl

/-- Entrywise scalar extension commutes with the actual determinant. -/
theorem coordinateScalarExtension_det (φ : K →+* L)
    (R : Representation K G (m → K)) (g : G) :
    LinearMap.det (coordinateScalarExtension φ R g) = φ (LinearMap.det (R g)) := by
  change LinearMap.det (Matrix.toLin' ((LinearMap.toMatrix' (R g)).map φ)) = _
  rw [LinearMap.det_toLin']
  exact (φ.map_det (LinearMap.toMatrix' (R g))).symm.trans
    (congrArg φ (LinearMap.det_toMatrix' (R g)))

end Determinants

section Equivalence

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {R : Representation K G V} {S : Representation K G W}

/-- Actual equivalent representations have the same determinant at every group element. -/
theorem determinant_eq_of_representationEquiv (e : Representation.Equiv R S) (g : G) :
    LinearMap.det (R g) = LinearMap.det (S g) := by
  have he : S g = e.toLinearEquiv.toLinearMap.comp
      ((R g).comp e.toLinearEquiv.symm.toLinearMap) := by
    apply LinearMap.ext
    intro v
    change S g v = e.toLinearEquiv (R g (e.toLinearEquiv.symm v))
    calc
      _ = S g (e.toLinearEquiv (e.toLinearEquiv.symm v)) :=
        congrArg (S g) (e.toLinearEquiv.apply_symm_apply v).symm
      _ = _ := (congrArg (fun f => f (e.toLinearEquiv.symm v))
        (e.toIntertwiningMap.isIntertwining' g)).symm
  rw [he, LinearMap.det_conj]

end Equivalence

namespace Irr

variable {G : Type*} [Group G] [Finite G]

/-- A coefficient determinant afforded by the explicit cyclotomic realization. -/
def closureDeterminant (h : BrauerRealisationInput G) (χ : Irr G) :
    G →* cyclotomicClosureˣ :=
  coefficientDeterminant (h.realise χ.realization).representation

omit [Finite G] in
@[simp] theorem closureDeterminant_coe (h : BrauerRealisationInput G) (χ : Irr G) (g : G) :
    ((closureDeterminant h χ g : cyclotomicClosure) : ℂ) = (χ.determinant g : ℂ) := by
  change ((LinearMap.det ((h.realise χ.realization).representation g) : cyclotomicClosure) : ℂ) =
    LinearMap.det (χ.realization.representation g)
  have hd := determinant_eq_of_representationEquiv (h.realise χ.realization).equivalence g
  rw [coordinateScalarExtension_det] at hd
  exact hd.symm

/-- The irreducible determinant commutes with the actual coefficient Galois action. -/
theorem determinant_galoisConjugate (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) (g : G) :
    ((galoisConjugate h σ χ).determinant g : ℂ) =
      (σ (closureDeterminant h χ g : cyclotomicClosure) : ℂ) := by
  rw [galoisConjugate, determinant_ofOrdinary]
  change LinearMap.det (coordinateScalarExtension
    (cyclotomicClosure.subtype.comp σ.toRingHom)
    (h.realise χ.realization).representation g) = _
  rw [coordinateScalarExtension_det]
  rfl

end Irr

namespace VirtualCharacter

variable {G : Type*} [Group G] [Finite G]

/-- The cyclotomic value of the actual integral virtual trace. -/
def closureCharacter (v : VirtualCharacter G) (g : G) : cyclotomicClosure :=
  v.sum fun χ n => (n : cyclotomicClosure) * χ.closureValue g

@[simp] theorem closureCharacter_coe (v : VirtualCharacter G) (g : G) :
    (closureCharacter v g : ℂ) = character v g := by
  simp [closureCharacter, character, Finsupp.sum]

/-- Galois conjugation on the actual integral irreducible basis. -/
def galois (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter G) :
    VirtualCharacter G := v.mapDomain (Irr.galoisConjugate h σ)

@[simp] theorem galois_zero (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : galois h σ 0 = 0 := by simp [galois]

@[simp] theorem galois_single (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) (n : ℤ) :
    galois h σ (Finsupp.single χ n) = Finsupp.single (Irr.galoisConjugate h σ χ) n := by
  simp [galois]

@[simp] theorem galois_add (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v w : VirtualCharacter G) :
    galois h σ (v + w) = galois h σ v + galois h σ w := Finsupp.mapDomain_add

@[simp] theorem closureCharacter_zero (g : G) : closureCharacter (0 : VirtualCharacter G) g = 0 := by
  simp [closureCharacter]

@[simp] theorem closureCharacter_add (v w : VirtualCharacter G) (g : G) :
    closureCharacter (v + w) g = closureCharacter v g + closureCharacter w g :=
  Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])

@[simp] theorem closureCharacter_single (χ : Irr G) (n : ℤ) (g : G) :
    closureCharacter (Finsupp.single χ n) g = (n : cyclotomicClosure) * χ.closureValue g := by
  simp [closureCharacter]

theorem character_galois (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter G) (g : G) :
    character (galois h σ v) g = (σ (closureCharacter v g) : ℂ) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single χ n => simp

/-- Fixed actual values imply fixed virtual character, by coefficient recovery. -/
theorem galois_eq_self (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter G)
    (hv : ∀ g, σ (closureCharacter v g) = closureCharacter v g) : galois h σ v = v := by
  apply character_injective
  funext g
  rw [character_galois, hv, closureCharacter_coe]

/-- The coefficient determinant of an integral virtual character. -/
def closureDeterminant (h : BrauerRealisationInput G) (v : VirtualCharacter G) :
    G →* cyclotomicClosureˣ := v.prod fun χ n => (χ.closureDeterminant h) ^ n

omit [Finite G] in
@[simp] theorem closureDeterminant_zero (h : BrauerRealisationInput G) :
    closureDeterminant h (0 : VirtualCharacter G) = 1 := by simp [closureDeterminant]

omit [Finite G] in
@[simp] theorem closureDeterminant_single (h : BrauerRealisationInput G) (χ : Irr G) (n : ℤ) :
    closureDeterminant h (Finsupp.single χ n) = χ.closureDeterminant h ^ n :=
  Finsupp.prod_single_index (by ext g; simp)

omit [Finite G] in
@[simp] theorem closureDeterminant_add (h : BrauerRealisationInput G) (v w : VirtualCharacter G) :
    closureDeterminant h (v + w) = closureDeterminant h v * closureDeterminant h w := by
  apply Finsupp.prod_add_index'
  · intro χ; ext g; simp
  · intro χ m n; ext g; simp [zpow_add]

omit [Finite G] in
@[simp] theorem closureDeterminant_coe (h : BrauerRealisationInput G)
    (v : VirtualCharacter G) (g : G) :
    ((closureDeterminant h v g : cyclotomicClosure) : ℂ) = (determinant v g : ℂ) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single χ n =>
    simp only [closureDeterminant_single, determinant_single, MonoidHom.zpow_apply,
      Units.val_zpow_eq_zpow_val]
    change (algebraMap cyclotomicClosure ℂ)
      ((χ.closureDeterminant h g : cyclotomicClosure) ^ n) = _
    rw [map_zpow₀]
    exact congrArg (fun z : ℂ => z ^ n) (Irr.closureDeterminant_coe h χ g)

/-- Determinants commute with coefficient Galois action for actual integral virtual characters. -/
theorem determinant_galois (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter G) (g : G) :
    (determinant (galois h σ v) g : ℂ) =
      (σ (closureDeterminant h v g : cyclotomicClosure) : ℂ) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single χ n =>
    simp only [galois_single, determinant_single, closureDeterminant_single,
      MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, Irr.determinant_galoisConjugate]
    rw [map_zpow₀]
    exact (map_zpow₀ (algebraMap cyclotomicClosure ℂ)
      (σ (χ.closureDeterminant h g : cyclotomicClosure)) n).symm

end VirtualCharacter
end Feit
