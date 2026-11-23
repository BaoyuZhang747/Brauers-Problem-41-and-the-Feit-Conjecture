import Feit.UniversalCentralQuotient
import Feit.CenterQuotientAutomorphisms
import Feit.ComponentCharacterStabilizer

/-!
# Full character stabilizers under the actual universal-cover map

Current manuscript `e7_complete.tex`, W7/W8 of the reviewed original
composition: descent and unique lifting identify the entire character
stabilizers of an original quotient character and its same inflation.
The automorphism lifting map is proved surjective; this is not an input.
The same lemma is used in the connected-involution pullback and in the
final descent to the simple group. No E7 branch conclusion is assumed.
-/

noncomputable section
namespace Feit.E7CoverFullStabilizerR43

universe u
variable {U S : Type u} [Group U] [Group S]
  (C : UniversalPerfectCentralCover U S)
  (hS : Subgroup.center S = ⊥)

/-- Descent is along the actual projection, whose kernel is the whole centre. -/
def automorphismDescent : MulAut U →* MulAut S :=
  CenterQuotientAutomorphisms.automorphismHom C.projection C.surjective
    (C.center_eq_projection_kernel hS).symm

@[simp] theorem automorphismDescent_projection (a : MulAut U) (x : U) :
    automorphismDescent C hS a (C.projection x) = C.projection (a x) :=
  CenterQuotientAutomorphisms.automorphismHom_projection _ _ _ a x

/-- Uniqueness of universal lifts recovers every original automorphism. -/
@[simp] theorem lift_descent (a : MulAut U) :
    C.automorphismLift (automorphismDescent C hS a) = a := by
  have he : a.toMonoidHom = C.liftHom (automorphismDescent C hS a) := by
    apply C.liftHom_unique
    ext x
    exact (automorphismDescent_projection C hS a x).symm
  ext x
  change C.liftHom (automorphismDescent C hS a) x = a x
  exact congrArg (fun f : U →* U => f x) he.symm

/-- Descent recovers the prescribed quotient automorphism on every point. -/
@[simp] theorem descent_lift (a : MulAut S) :
    automorphismDescent C hS (C.automorphismLift a) = a := by
  ext s
  obtain ⟨x, rfl⟩ := C.surjective s
  rw [automorphismDescent_projection, C.automorphismLift_projection]

include hS in
theorem automorphismLift_surjective : Function.Surjective C.automorphismLift :=
  fun a => ⟨automorphismDescent C hS a, lift_descent C hS a⟩

/-- The whole automorphism groups are identified, not only a lift subgroup. -/
def automorphismEquiv : MulAut S ≃* MulAut U :=
  MulEquiv.ofBijective C.automorphismLift
    ⟨C.automorphismLift_injective, automorphismLift_surjective C hS⟩

variable (χ : OrdinaryIrreducibleCharacter U) (ρ : OrdinaryIrreducibleCharacter S)
  (hchar : ∀ x, χ.character x = ρ.character (C.projection x))

include hchar in
/-- Stabilizer comparison uses the same inflated character on all points. -/
theorem lift_mem_stabilizer_iff (a : MulAut S) :
    C.automorphismLift a ∈ χ.automorphismStabilizer ↔
      a ∈ ρ.automorphismStabilizer := by
  constructor
  · intro ha s
    obtain ⟨x, rfl⟩ := C.surjective s
    have hx := ha x
    rwa [hchar, hchar, C.automorphismLift_projection] at hx
  · intro ha x
    rw [hchar, hchar, C.automorphismLift_projection]
    exact ha (C.projection x)

include hS hchar in
/-- Exact full-stabilizer equality for connected84 pullback and final E7 descent. -/
theorem stabilizer_map_lift :
    ρ.automorphismStabilizer.map C.automorphismLift = χ.automorphismStabilizer := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (lift_mem_stabilizer_iff C χ ρ hchar b).mpr hb
  · intro ha
    obtain ⟨b, rfl⟩ := automorphismLift_surjective C hS a
    exact ⟨b, (lift_mem_stabilizer_iff C χ ρ hchar b).mp ha, rfl⟩

include hchar in
/-- The inverse descent identifies the full quotient-character stabilizer. -/
theorem stabilizer_map_descent :
    χ.automorphismStabilizer.map (automorphismDescent C hS) =
      ρ.automorphismStabilizer := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    apply (lift_mem_stabilizer_iff C χ ρ hchar _).mp
    rw [lift_descent]
    exact hb
  · intro ha
    refine ⟨C.automorphismLift a,
      (lift_mem_stabilizer_iff C χ ρ hchar a).mpr ha, ?_⟩
    exact descent_lift C hS a

end Feit.E7CoverFullStabilizerR43
