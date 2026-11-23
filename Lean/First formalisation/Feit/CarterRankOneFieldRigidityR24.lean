import Feit.CarterRankOneDiagonalTorusR24
import Feit.CarterTorusRootParameterActionR23
import Feit.FiniteFieldAdditiveSquaresR24

/-! A supplied rank-one map matching the two original root ranges makes the
original torus orbit of the pinned parameter one additively generate the field.
Consequently an inner original field power is trivial on the pinned field.
No pointwise identification of the SL2 parameters with the pinning is assumed.
Construction of the matching rank-one map remains a separate obligation. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRankOneFieldRigidityR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTorusRootParameterActionR23 SL2BruhatCoordinatesR19

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (i : b.support) (φ : Matrix.SpecialLinearGroup (Fin 2) k →* G)
  (hupper : (φ.comp upperHom).range = C.rootGroup i.val)

/-- The canonical additive comparison of the supplied upper parameters with
the original pinning. No field-linearity is asserted. -/
def upperParameter : k →+ k :=
  let f : Multiplicative k →* Multiplicative k :=
    (rootParameterEquiv C pin i.val).symm.toMonoidHom.comp
      ((φ.comp upperHom).codRestrict (C.rootGroup i.val) fun x => by
        rw [← hupper]
        exact ⟨x, rfl⟩)
  { toFun := fun x => (f (Multiplicative.ofAdd x)).toAdd
    map_zero' := f.map_one
    map_add' := fun x y => f.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }

theorem upperParameter_value (x : k) :
    pin.x i.val (Multiplicative.ofAdd (upperParameter C pin i φ hupper x)) =
      φ (upper x) := by
  let y : C.rootGroup i.val := ⟨(φ.comp upperHom) (Multiplicative.ofAdd x), by
    rw [← hupper]
    exact ⟨Multiplicative.ofAdd x, rfl⟩⟩
  calc
    pin.x i.val (Multiplicative.ofAdd (upperParameter C pin i φ hupper x)) =
        (φ.comp upperHom) (Multiplicative.ofAdd x) := by
      change pin.x i.val ((rootParameterEquiv C pin i.val).symm y) = (y : G)
      exact congrArg (fun z : C.rootGroup i.val => (z : G))
        ((rootParameterEquiv C pin i.val).apply_symm_apply y)
    _ = φ (upper x) := congrArg φ (upperHom_apply (Multiplicative.ofAdd x))

theorem upperParameter_surjective :
    Function.Surjective (upperParameter C pin i φ hupper) := by
  intro y
  have hm : pin.x i.val (Multiplicative.ofAdd y) ∈ C.rootGroup i.val := by
    rw [← pin.range_eq i.val]
    exact ⟨Multiplicative.ofAdd y, rfl⟩
  rw [← hupper] at hm
  obtain ⟨x, hx⟩ := hm
  refine ⟨x.toAdd, ?_⟩
  apply Multiplicative.ofAdd.injective
  apply pin.injective i.val
  rw [upperParameter_value]
  simpa only [MonoidHom.comp_apply, upperHom_apply] using hx

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C)
  (hlower : (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val))

include hBN hproduct hroot hgeo hupper hlower in
theorem torusParameterOneSpan_eq_top : torusParameterOneSpan C hBN pin i.val = ⊤ := by
  let f := upperParameter C pin i φ hupper
  obtain ⟨t₀, ht₀⟩ := upperParameter_surjective C pin i φ hupper (1 : k)
  have ht₀ne : t₀ ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at ht₀
    exact zero_ne_one ht₀
  have hv₀ : φ (upper t₀) = pin.x i.val (Multiplicative.ofAdd (1 : k)) := by
    rw [← upperParameter_value C pin i φ hupper t₀, ht₀]
  let H := torusParameterOneSpan C hBN pin i.val
  let f₀ : k →+ k :=
    { toFun := fun x => f (x * t₀)
      map_zero' := by rw [zero_mul, map_zero]
      map_add' := fun x y => by rw [add_mul, map_add] }
  have hsq (s : k) : s ^ 2 ∈ H.comap f₀ := by
    change f (s ^ 2 * t₀) ∈ H
    by_cases hs : s = 0
    · simp [hs, map_zero]
    let d : D.T := ⟨φ (diagonal s hs),
      CarterRankOneDiagonalTorusR24.diagonal_image_mem_torus
        C hBN pin hproduct hroot hgeo i φ hupper hlower s hs⟩
    have hv : f (s ^ 2 * t₀) =
        (torusParameterAction C hBN pin i.val d (Multiplicative.ofAdd (1 : k))).toAdd := by
      apply Multiplicative.ofAdd.injective
      apply pin.injective i.val
      change pin.x i.val (Multiplicative.ofAdd (f (s ^ 2 * t₀))) =
        pin.x i.val (torusParameterAction C hBN pin i.val d (Multiplicative.ofAdd (1 : k)))
      rw [upperParameter_value, torusParameterAction_value]
      change φ (upper (s ^ 2 * t₀)) =
        φ (diagonal s hs) * pin.x i.val (Multiplicative.ofAdd (1 : k)) *
          (φ (diagonal s hs))⁻¹
      calc
        φ (upper (s ^ 2 * t₀)) =
            φ (diagonal s hs * upper t₀ * (diagonal s hs)⁻¹) :=
          congrArg φ (diagonal_upper_conjugate s hs t₀).symm
        _ = _ := by rw [map_mul, map_mul, map_inv, hv₀]
    rw [hv]
    exact AddSubgroup.subset_closure ⟨d, rfl⟩
  apply top_unique
  intro y _
  obtain ⟨t, ht⟩ := upperParameter_surjective C pin i φ hupper y
  have hm := FiniteFieldAdditiveSquaresR24.mem_of_sq_mem (H.comap f₀) hsq (t / t₀)
  change f ((t / t₀) * t₀) ∈ H at hm
  rw [div_mul_cancel₀ _ ht₀ne] at hm
  exact ht ▸ hm

variable (F : FieldAction C pin)

include hBN hproduct hroot hgeo hupper hlower in
theorem sigma_pow_eq_one_of_inner (m : ℕ) (g : G)
    (hinner : F.phi ^ m = MulAut.conj g) : F.sigma ^ m = 1 := by
  apply RingEquiv.ext
  intro x
  change (F.sigma ^ m) x = x
  apply field_power_fixes_torus_parameter_span C hBN pin hproduct F m g hinner i.val x
  rw [torusParameterOneSpan_eq_top C pin i φ hupper hBN hproduct hroot hgeo hlower]
  exact AddSubgroup.mem_top x

end Feit.CarterRankOneFieldRigidityR24
