import Feit.OddDOriginalRepeatedPlaneActionR67
import Feit.OddDOriginalRepeatedRegularComponentR67
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Commutator.Basic

/-! The actual internal Spin plane in the repeated odd-D pair centralizer.

SOURCE DRAFT FOR INDEPENDENT REVIEW: the actual frame, natural map, unipotent,
grading and pair geometry remain explicit. The selected projection, scalar
evaluation, pair commutation and component inclusion are native deductions.
No compiler has accepted this draft and no manuscript credit is inferred. Source allocation: ROOT b18553 / REVIEW037d, Grove69/70/78
uniform hyperbolic-subspace chart, GM1.1.3 connected-image/component laws.
-/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement Matrix
namespace Feit.OddDOriginalRepeatedSpinPlaneR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedPairTensorR67
open OddDOriginalRepeatedPlaneActionR67 OddDOriginalRepeatedProjectiveCentralizerR67
open OddDOriginalRepeatedIdentityComponentR67 OddDOriginalRepeatedRegularComponentR67

section Coordinates
variable {K : Type*} [Field K]

/-- The standard hyperbolic-subspace Spin torus; its scalar coordinate is
retained, so natural coordinates alone are never used to identify a lift. -/
def spinCoordinates (d : ℕ) : Subgroup ((Fin d → Kˣ) × Kˣ) where
  carrier := {x | x.2 ^ 2 = ∏ i, x.1 i}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change (x.2 * y.2)^2 = ∏ i, x.1 i * y.1 i
    rw [mul_pow, hx, hy, Finset.prod_mul_distrib]
  inv_mem' := by
    intro x hx
    change (x.2⁻¹)^2 = ∏ i, (x.1 i)⁻¹
    rw [inv_pow, hx, Finset.prod_inv_distrib]

def centralCoordinate (d : ℕ) : spinCoordinates (K := K) d :=
  ⟨(fun _ => 1, -1), by
    change (-1 : Kˣ)^2 = ∏ _ : Fin d, (1 : Kˣ)
    simp⟩

def repeatedCoordinates (d : ℕ) (z : Kˣ) : spinCoordinates (K := K) d :=
  ⟨(fun _ => z^2, z^d), by
    change (z^d)^2 = ∏ _ : Fin d, z^2
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (pow_right_comm z d 2)⟩

def repeatedCoordinatesHom (d : ℕ) : Kˣ →* spinCoordinates (K := K) d where
  toFun := repeatedCoordinates d
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · funext i; simp [repeatedCoordinates]
    · simp [repeatedCoordinates]
  map_mul' z w := by
    apply Subtype.ext
    apply Prod.ext
    · funext i; simp [repeatedCoordinates, mul_pow]
    · simp [repeatedCoordinates, mul_pow]

theorem repeatedCoordinates_negative_one (d : ℕ) (hd : Odd d) :
    repeatedCoordinates (K := K) d (-1) = centralCoordinate d := by
  apply Subtype.ext
  apply Prod.ext
  · funext i; simp [repeatedCoordinates, centralCoordinate]
  · exact hd.neg_one_pow
end Coordinates

section Commutation
variable {K G H : Type*} [Field K] [IsAlgClosed K] [Group G] [Group H]

theorem units_have_square_root (z : Kˣ) : ∃ w : Kˣ, w^2 = z := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : K) (by decide : 0 < (2 : ℕ))
  have hn : w ≠ 0 := by
    intro h
    have : (z : K) = 0 := by simpa [h] using hw.symm
    exact z.ne_zero this
  refine ⟨Units.mk0 w hn, ?_⟩
  apply Units.ext
  exact hw

/-- Square-divisible parameter groups remove a central order-two discrepancy.
This is used only at the same actual Spin natural map below. -/
theorem square_parameter_commutes (pi : G →* H) (lam : Kˣ →* G) (b : G)
    (hkernel : ∀ k : G, pi k = 1 → k ∈ Subgroup.center G ∧ k^2 = 1)
    (hcomm : ∀ z : Kˣ, Commute (pi (lam z)) (pi b)) :
    ∀ z : Kˣ, Commute (lam z) b := by
  intro z
  obtain ⟨w,hw⟩ := units_have_square_root z
  let k := ⁅lam w,b⁆
  have hpi : pi k = 1 := by
    dsimp [k]
    rw [map_commutatorElement]
    exact (hcomm w).commutator_eq
  obtain ⟨hk,hksq⟩ := hkernel k hpi
  have hconj : lam w * k * (lam w)⁻¹ = k := by
    have hc := Subgroup.mem_center_iff.mp hk (lam w)
    calc
      _ = k * lam w * (lam w)⁻¹ := by rw [hc]
      _ = k := by simp [mul_assoc]
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← hw, map_pow, pow_two, commutatorElement_mul_left_eq_conj_mul]
  change lam w * k * (lam w)⁻¹ * k = 1
  rw [hconj, ← pow_two, hksq]
end Commutation


section UniversalChart
variable {K N : Type*} [Field K] [Fintype N] [DecidableEq N]
variable {Spin : Type*} [Group Spin]

/-- Literal polar-form conditions on the actual selected hyperbolic subspace.
J is the polar Gram matrix; Grove's B is J/2. The source-to-Clifford/Spin
identification for the same natural map remains an explicit applicability
obligation of the published chart dictionary, not a consequence of its name. -/
structure HyperbolicFrameConditions (J : Matrix N N K) (d : ℕ)
    (e f : Fin d → N → K) (perp : Submodule K (N → K)) : Prop where
  symmetric : J.transpose = J
  nonsingular : IsUnit J.det
  positive_isotropic : ∀ i j, dotProduct (e i) (J *ᵥ e j) = 0
  negative_isotropic : ∀ i j, dotProduct (f i) (J *ᵥ f j) = 0
  dual_columns : ∀ i j, dotProduct (e i) (J *ᵥ f j) = if i = j then 1 else 0
  complement : ∀ v, v ∈ perp ↔
    (∀ i, dotProduct v (J *ᵥ e i) = 0) ∧ (∀ i, dotProduct v (J *ᵥ f i) = 0)

/-- Uniform Grove hyperbolic-subspace chart laws. This interface has no X,
gamma, selected manuscript block, pair component, orbit or character in it.
The chart is the same ambient Clifford product c^-1 prod(a_i e_i f_i+f_i e_i).
Its established interpretation and actual Spin natural map are source inputs;
the original selected cocharacter and all pair conclusions are deductions. -/
structure PublishedHyperbolicChartInput (J : Matrix N N K) (h2 : (2 : K) ≠ 0)
    (pi : Spin →* (Matrix N N K)ˣ) (z0 : Spin) (d : ℕ)
    (e f : Fin d → N → K) (perp : Submodule K (N → K))
    (frameEvidence : HyperbolicFrameConditions J d e f perp)
    (chart : spinCoordinates (K := K) d →* Spin) : Prop where
  positive_action : ∀ c j, (pi (chart c)).val *ᵥ e j = (c.val.1 j : K) • e j
  negative_action : ∀ c j, (pi (chart c)).val *ᵥ f j = (((c.val.1 j)⁻¹ : Kˣ) : K) • f j
  complement_action : ∀ c v, v ∈ perp → (pi (chart c)).val *ᵥ v = v
  scalar_coordinate : chart (centralCoordinate d) = z0
  natural_kernel : ∀ g, pi g = 1 → g ∈ Subgroup.center Spin ∧ g^2 = 1

end UniversalChart

universe u v
section Geometry
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (A : AlgebraicComponentLanguage.{u,v} K)

/-- Uniform regularity calculus and connected-component maximality for actual
reduced algebraic groups. No original Spin pair or desired component occurs. -/
structure PublishedComponentImageCalculus : Prop where
  regular_comp : ∀ {G H P : Type u} [Group G] [Group H] [Group P]
    (g : A.Geometry G) (h : A.Geometry H) (p : A.Geometry P)
    (f : G →* H) (k : H →* P), A.Regular g h f → A.Regular h p k →
      A.Regular g p (k.comp f)
  regular_restrict : ∀ {G H : Type u} [Group G] [Group H]
    (g : A.Geometry G) (h : A.Geometry H) (S : Subgroup H) (s : A.Geometry ↥S)
    (f : G →* H) (k : G →* S), A.SubgroupModel h S s → S.subtype.comp k = f →
      A.Regular g h f → A.Regular g s k
  connected_le_component : ∀ {G : Type u} [Group G]
    (g : A.Geometry G) (S : Subgroup G), A.Connected g S → S ≤ A.component g
end Geometry

section Original
variable {K : Type u} [Field K] [IsAlgClosed K] {s t : ℕ}
variable (lengths : SignIndex s t → ℕ)
variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)
variable (a : Fin (t-s)) (C : (Matrix (Fin 2) (Fin 2) K)ˣ)
variable (hC : Mul.mul (α := Matrix (Fin 2) (Fin 2) K) C.val.transpose
  (B (Sum.inr a)) * C.val = hyperbolicPlane)
variable (frame : SelectedTensorFrame lengths a C)

/-- This is the literal complement of the selected tensor summand. The
HyperbolicFrameConditions below binds it to the actual orthogonal complement. -/
def outsideSelected : Submodule K (TensorIndex lengths → K) where
  carrier := {v | ∀ p : Fin (lengths (Sum.inr a)) × Fin 2, v ⟨Sum.inr a,p⟩ = 0}
  zero_mem' := by simp
  add_mem' := by intro v w hv hw p; simp [hv p, hw p]
  smul_mem' := by intro r v hv p; simp [hv p]

variable (Spin : Type u) [Group Spin]
variable (pi : Spin →* (Matrix (TensorIndex lengths) (TensorIndex lengths) K)ˣ)
variable (z0 : Spin) (h2 : (2 : K) ≠ 0)
variable (frameEvidence : HyperbolicFrameConditions J (lengths (Sum.inr a))
  (fun j => tensorColumn lengths a C (frame.positive j) 0)
  (fun j => tensorColumn lengths a C (frame.negative j) 1) (outsideSelected lengths a))
variable (chart : spinCoordinates (K := K) (lengths (Sum.inr a)) →* Spin)
variable (H : PublishedHyperbolicChartInput J h2 pi z0 (lengths (Sum.inr a))
  (fun j => tensorColumn lengths a C (frame.positive j) 0)
  (fun j => tensorColumn lengths a C (frame.negative j) 1) (outsideSelected lengths a)
  frameEvidence chart)

def originalSpinPlane : Kˣ →* Spin := chart.comp (repeatedCoordinatesHom (lengths (Sum.inr a)))

include H in
theorem original_spin_plane_negative_one (hodd : Odd (lengths (Sum.inr a))) :
    originalSpinPlane lengths a Spin chart (-1) = z0 := by
  change chart (repeatedCoordinates (lengths (Sum.inr a)) (-1)) = z0
  rw [repeatedCoordinates_negative_one _ hodd]
  exact H.scalar_coordinate

include L H in
theorem original_spin_plane_projection (z : Kˣ) :
    (pi (originalSpinPlane lengths a Spin chart z)).val =
      (onePlanePairHom lengths J X B reduce embed L a C hC (z^2)).val.val.val := by
  apply original_plane_matrix_from_columns lengths J X B reduce embed L a C hC frame (z^2)
  · intro j
    simpa only [originalSpinPlane, MonoidHom.comp_apply, repeatedCoordinatesHom,
      MonoidHom.coe_mk, OneHom.coe_mk, repeatedCoordinates] using H.positive_action (repeatedCoordinates _ z) j
  · intro j
    simpa only [originalSpinPlane, MonoidHom.comp_apply, repeatedCoordinatesHom,
      MonoidHom.coe_mk, OneHom.coe_mk, repeatedCoordinates] using H.negative_action (repeatedCoordinates _ z) j
  · intro w hw
    exact H.complement_action (repeatedCoordinates _ z) w hw

variable (uSO : naturalSO J 0) (hu : IsNilpotent (uSO.val.val.val - 1))
variable (hX : X = AllCharacteristicCayleyR2.cayley (1/2 : K) (1/2 : K) uSO.val.val.val)
variable (uSpin : Spin) (hupi : (pi uSpin).val = uSO.val.val.val)
variable (gammaSpin : Kˣ →* Spin)
variable (hgamma : ∀ r, (pi (gammaSpin r)).val = centeredGamma lengths r)

include L H hC h2 hu hX hupi in
theorem original_spin_plane_commutes_unipotent (z : Kˣ) :
    Commute (originalSpinPlane lengths a Spin chart z) uSpin := by
  refine square_parameter_commutes pi (originalSpinPlane lengths a Spin chart) uSpin H.natural_kernel ?_ z
  intro w
  apply Units.ext
  change (pi (originalSpinPlane lengths a Spin chart w)).val * (pi uSpin).val =
    (pi uSpin).val * (pi (originalSpinPlane lengths a Spin chart w)).val
  rw [hupi, original_spin_plane_projection lengths J X B reduce embed L a C hC frame Spin pi z0 h2 frameEvidence chart H]
  apply (commutes_cayley_iff h2
    (onePlanePairHom lengths J X B reduce embed L a C hC (w^2)).val.val
    uSO.val.val.val hu).mp
  rw [← hX]
  exact (onePlanePairHom lengths J X B reduce embed L a C hC (w^2)).val.property.2

include L H hC hgamma in
theorem original_spin_plane_commutes_gamma (z r : Kˣ) :
    Commute (originalSpinPlane lengths a Spin chart z) (gammaSpin r) := by
  refine square_parameter_commutes pi (originalSpinPlane lengths a Spin chart) (gammaSpin r) H.natural_kernel ?_ z
  intro w
  apply Units.ext
  change (pi (originalSpinPlane lengths a Spin chart w)).val * (pi (gammaSpin r)).val =
    (pi (gammaSpin r)).val * (pi (originalSpinPlane lengths a Spin chart w)).val
  rw [hgamma, original_spin_plane_projection lengths J X B reduce embed L a C hC frame Spin pi z0 h2 frameEvidence chart H]
  exact (onePlanePairHom lengths J X B reduce embed L a C hC (w^2)).property.2 r

def originalPairSpin : Subgroup Spin := Subgroup.centralizer (insert uSpin (Set.range gammaSpin))

include L H hC h2 hu hX hupi hgamma in
theorem original_spin_plane_mem_pair (z : Kˣ) :
    originalSpinPlane lengths a Spin chart z ∈ originalPairSpin Spin uSpin gammaSpin := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro b hb
  rcases Set.mem_insert_iff.mp hb with hb | hb
  · subst b
    exact (original_spin_plane_commutes_unipotent lengths J X B reduce embed L a C hC frame
      Spin pi z0 h2 frameEvidence chart H uSO hu hX uSpin hupi z).eq.symm
  · obtain ⟨r,rfl⟩ := hb
    exact (original_spin_plane_commutes_gamma lengths J X B reduce embed L a C hC frame
      Spin pi z0 h2 frameEvidence chart H gammaSpin hgamma z r).eq.symm

def originalSpinPlaneInPair : Kˣ →* originalPairSpin Spin uSpin gammaSpin where
  toFun z := ⟨originalSpinPlane lengths a Spin chart z,
    original_spin_plane_mem_pair lengths J X B reduce embed L a C hC frame
      Spin pi z0 h2 frameEvidence chart H uSO hu hX uSpin hupi gammaSpin hgamma z⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' z w := by apply Subtype.ext; exact map_mul _ _ _



variable (A : AlgebraicComponentLanguage.{u,v} K)
variable (R : RegularComponentLanguage A)
variable (imageLaws : PublishedConnectedImageLaws A R)
variable (calculus : PublishedComponentImageCalculus A)
variable (unitGeometry : A.Geometry Kˣ)
variable (coordinateGeometry : A.Geometry (spinCoordinates (K := K) (lengths (Sum.inr a))))
variable (spinGeometry : A.Geometry Spin)
variable (pairGeometry : A.Geometry ↥(originalPairSpin Spin uSpin gammaSpin))
variable (unitModel : R.GmModel unitGeometry)
variable (pairModel : A.SubgroupModel spinGeometry
  (originalPairSpin Spin uSpin gammaSpin) pairGeometry)
variable (coordinateRegular : A.Regular unitGeometry coordinateGeometry
  (repeatedCoordinatesHom (lengths (Sum.inr a))))
variable (chartRegular : A.Regular coordinateGeometry spinGeometry chart)

include imageLaws calculus unitModel pairModel coordinateRegular chartRegular in
/-- The regularity inputs concern the standard Laurent coordinates and the
uniform ambient Clifford chart. Regularity of the ORIGINAL restricted map,
its connected image and its containment in the pair component are derived.
All geometry/model inhabitants still need the actual original interpretation.
Neither the field nor the selected Gram frame is asserted to be rational. -/
theorem original_spin_plane_pair_component :
    (originalSpinPlaneInPair lengths J X B reduce embed L a C hC frame
      Spin pi z0 h2 frameEvidence chart H uSO hu hX uSpin hupi gammaSpin hgamma).range ≤
        A.component pairGeometry := by
  let lamPair := originalSpinPlaneInPair lengths J X B reduce embed L a C hC frame
    Spin pi z0 h2 frameEvidence chart H uSO hu hX uSpin hupi gammaSpin hgamma
  have hambient : A.Regular unitGeometry spinGeometry
      (originalSpinPlane lengths a Spin chart) :=
    calculus.regular_comp unitGeometry coordinateGeometry spinGeometry
      (repeatedCoordinatesHom (lengths (Sum.inr a))) chart coordinateRegular chartRegular
  have hsquare : (originalPairSpin Spin uSpin gammaSpin).subtype.comp lamPair =
      originalSpinPlane lengths a Spin chart := by
    apply MonoidHom.ext
    intro z
    rfl
  have hregular : A.Regular unitGeometry pairGeometry lamPair :=
    calculus.regular_restrict unitGeometry spinGeometry
      (originalPairSpin Spin uSpin gammaSpin) pairGeometry
      (originalSpinPlane lengths a Spin chart) lamPair pairModel hsquare hambient
  exact calculus.connected_le_component pairGeometry lamPair.range
    (imageLaws.image_connected unitGeometry pairGeometry lamPair hregular
      (imageLaws.gm_connected unitGeometry unitModel))

include L H hC hu hX hupi hgamma imageLaws calculus unitModel pairModel coordinateRegular chartRegular in
/-- The actual odd-multiplicity Spin plane places the natural-cover scalar
z0 in the identity component of the SAME (uSpin,gammaSpin) centralizer.
This is the geometric inclusion needed in the repeated-parts argument.
Full component kernel, rational orbit/stabilizer and character deductions are
not conclusions here, and no such outcomes are supplied as original inputs. -/
theorem original_z0_mem_pair_component (hodd : Odd (lengths (Sum.inr a))) :
    z0 ∈ (A.component pairGeometry).map
      (originalPairSpin Spin uSpin gammaSpin).subtype := by
  let lamPair := originalSpinPlaneInPair lengths J X B reduce embed L a C hC frame
    Spin pi z0 h2 frameEvidence chart H uSO hu hX uSpin hupi gammaSpin hgamma
  have hle : lamPair.range ≤ A.component pairGeometry :=
    original_spin_plane_pair_component lengths J X B reduce embed L a C hC frame
      Spin pi z0 h2 frameEvidence chart H uSO hu hX uSpin hupi gammaSpin hgamma
      A R imageLaws calculus unitGeometry coordinateGeometry spinGeometry pairGeometry
      unitModel pairModel coordinateRegular chartRegular
  apply Subgroup.mem_map.mpr
  refine ⟨lamPair (-1), hle (MonoidHom.mem_range.mpr ⟨-1,rfl⟩), ?_⟩
  change originalSpinPlane lengths a Spin chart (-1) = z0
  exact original_spin_plane_negative_one (lengths := lengths) (J := J)
    (a := a) (C := C) (frame := frame) (Spin := Spin) (pi := pi) (z0 := z0)
    (h2 := h2) (frameEvidence := frameEvidence) (chart := chart) H hodd

end Original
end Feit.OddDOriginalRepeatedSpinPlaneR67
