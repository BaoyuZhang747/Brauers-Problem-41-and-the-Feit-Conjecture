import Feit.HigherBSingletonNormalSpinorR55
import Mathlib.GroupTheory.Commutator.Basic

/-! The actual Omega subgroup on the literal split-Q matrix model. We use
the commutator of the FULL orthogonal group, restrict it to determinant one,
and embed it in the existing SO semidirect qFrobenius group. Coefficient
stability and ambient normality are derived without spinor naturality.

The final kernel identification consumes precisely Taylor 11.50--11.51 on
this SAME form/theta (registered R34 odd-B dictionary), with odd
characteristic explicit. Dimension is 9+2*r, Witt index 4+r; hence none of
Taylor's dimension-four/characteristic-two exceptions applies. The precise
published input remains conditional; no theta inhabitant, Spin cover,
original ordinary character or full-automorphism population is asserted. -/
noncomputable section
open scoped Classical MatrixGroups
set_option Elab.async false
namespace Feit.HigherBSingletonOriginalOmegaR55
open Matrix HigherBSingletonSplitOrthogonalR55
open HigherBSingletonOrthogonalFieldModelR55 OddOrthogonalSpinorTorusR34

variable (k : Type) [Field k] (r : ℕ)

private def inclusion : specialOrthogonal k r →* orthogonal k r :=
  Subgroup.inclusion (show specialOrthogonal k r ≤ orthogonal k r from inf_le_left)

private def orthogonalField (sigma : k ≃+* k) : MulAut (orthogonal k r) where
  toFun g := ⟨MatrixGraphFrobeniusR3.coefficients sigma g.val,
    coefficients_mem_orthogonal k r sigma g.val g.property⟩
  invFun g := ⟨MatrixGraphFrobeniusR3.coefficients sigma.symm g.val,
    coefficients_mem_orthogonal k r sigma.symm g.val g.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [MatrixGraphFrobeniusR3.coefficients_val]
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp [MatrixGraphFrobeniusR3.coefficients_val]
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (MatrixGraphFrobeniusR3.coefficients sigma) g.val h.val

/-- The literal full-orthogonal commutator, viewed inside SO. -/
def omegaSO : Subgroup (specialOrthogonal k r) :=
  (commutator (orthogonal k r)).comap (inclusion k r)

instance omegaSO_normal : (omegaSO k r).Normal :=
  inferInstanceAs ((commutator (orthogonal k r)).comap (inclusion k r)).Normal

private theorem field_mem_iff (sigma : k ≃+* k) (g : specialOrthogonal k r) :
    fieldAction k r sigma g ∈ omegaSO k r ↔ g ∈ omegaSO k r := by
  have he := Subgroup.characteristic_iff_comap_eq.mp
    (inferInstance : (commutator (orthogonal k r)).Characteristic)
    (orthogonalField k r sigma)
  have hm := congrArg (fun H : Subgroup (orthogonal k r) => inclusion k r g ∈ H) he
  exact Iff.of_eq hm

/-- The actual coefficient automorphism preserves this same commutator subgroup. -/
theorem omegaSO_field (sigma : k ≃+* k) :
    (omegaSO k r).map (fieldAction k r sigma).toMonoidHom = omegaSO k r := by
  apply le_antisymm
  · rintro g ⟨h, hh, rfl⟩
    exact (field_mem_iff k r sigma h).mpr hh
  · intro g hg
    obtain ⟨h, rfl⟩ := (fieldAction k r sigma).surjective g
    exact ⟨h, (field_mem_iff k r sigma h).mp hg, rfl⟩

variable [Finite k] (F : Type) [Field F] [Finite F]
  [Algebra F k] [Algebra.IsAlgebraic F k]

/-- The manuscript's Omega coordinate subgroup in the SAME ambient model. -/
def omega : Subgroup (Model k r F) :=
  (omegaSO k r).map (SemidirectProduct.inl : specialOrthogonal k r →* Model k r F)

theorem omega_le_normal : omega k r F ≤ normal k r F := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := hx
  change SemidirectProduct.inl g ∈ CyclicAutomorphismAmbient.normal (fieldAutomorphism k r F)
  simp [CyclicAutomorphismAmbient.normal]

private theorem phi_normalizes : phi k r F ∈ Subgroup.normalizer (omega k r F : Set (Model k r F)) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  have he : (MulAut.conj (phi k r F)).toMonoidHom.comp
      (SemidirectProduct.inl : specialOrthogonal k r →* Model k r F) =
      SemidirectProduct.inl.comp (fieldAutomorphism k r F).toMonoidHom := by
    apply MonoidHom.ext
    intro g
    change phi k r F * SemidirectProduct.inl g * (phi k r F)⁻¹ =
      SemidirectProduct.inl (fieldAutomorphism k r F g)
    exact congrArg Subtype.val
      (CyclicAutomorphismAmbient.conjugation_generator (fieldAutomorphism k r F) g)
  change ((omegaSO k r).map SemidirectProduct.inl).map
    (MulAut.conj (phi k r F)).toMonoidHom = (omegaSO k r).map SemidirectProduct.inl
  rw [Subgroup.map_map, he, ← Subgroup.map_map]
  exact congrArg (fun H : Subgroup (specialOrthogonal k r) =>
    H.map (SemidirectProduct.inl : specialOrthogonal k r →* Model k r F))
    (omegaSO_field k r (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F k))

/-- Normality is constructed from SO inner conjugation and the actual field generator. -/
theorem omega_normal : (omega k r F).Normal := by
  have hD : normal k r F ≤ Subgroup.normalizer (omega k r F : Set (Model k r F)) := by
    have hm := Subgroup.le_normalizer_map (H := omegaSO k r)
      (SemidirectProduct.inl : specialOrthogonal k r →* Model k r F)
    rw [Subgroup.normalizer_eq_top_iff.mpr (omegaSO_normal k r),
      ← MonoidHom.range_eq_map, SemidirectProduct.range_inl_eq_ker_rightHom] at hm
    exact hm
  have hphi := phi_normalizes k r F
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← (normal_complement k r F).sup_eq_top]
  exact sup_le hD (Subgroup.zpowers_le.mpr hphi)

variable (theta : orthogonal k r →* SquareClasses k)

/-- Exact Taylor kernel clause on the chosen split form and SAME theta.
This is established background, not a new assertion that a model is populated. -/
def TaylorKernelStatement : Prop :=
  (2 : k) ≠ 0 → ∀ g : specialOrthogonal k r,
    theta (inclusion k r g) = 1 ↔ inclusion k r g ∈ commutator (orthogonal k r)

variable (hodd : (2 : k) ≠ 0) (hTaylor : TaylorKernelStatement k r theta)

include hodd hTaylor in
/-- The actual normal-subgroup spinor kernel is the SAME constructed Omega. -/
theorem spinor_kernel :
    (HigherBSingletonNormalSpinorR55.spinor k r F theta).ker =
      (omega k r F).subgroupOf (normal k r F) := by
  apply Subgroup.ext
  intro g
  change theta (inclusion k r
    ((CyclicAutomorphismAmbient.normalEquiv (fieldAutomorphism k r F)).symm g)) = 1 ↔
      g.val ∈ omega k r F
  rw [hTaylor hodd]
  change ((CyclicAutomorphismAmbient.normalEquiv (fieldAutomorphism k r F)).symm g)
      ∈ omegaSO k r ↔ g.val ∈ (omegaSO k r).map SemidirectProduct.inl
  have he : SemidirectProduct.inl
      ((CyclicAutomorphismAmbient.normalEquiv (fieldAutomorphism k r F)).symm g) = g.val :=
    congrArg Subtype.val ((CyclicAutomorphismAmbient.normalEquiv
      (fieldAutomorphism k r F)).apply_symm_apply g)
  constructor
  · intro hg
    exact ⟨_, hg, he⟩
  · rintro ⟨x, hx, hxg⟩
    have hx' : x = (CyclicAutomorphismAmbient.normalEquiv
        (fieldAutomorphism k r F)).symm g :=
      SemidirectProduct.inl_injective (hxg.trans he.symm)
    exact hx' ▸ hx

include hodd hTaylor in
theorem special_mem_omega
    (hreflectionNorm : ∀ a, theta (HigherBSingletonThirdPlaneR55.reflection k r a) =
      QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a)
    (hSL3 : Group.IsPerfect (SL(3,k))) (M : SL(3,k)) :
    iota k r F (SpecialLinearGroup.toGL M, 1) ∈ omega k r F := by
  have hm := HigherBSingletonNormalSpinorR55.special_mem_kernel
    k r F theta hreflectionNorm hSL3 M
  rw [spinor_kernel k r F theta hodd hTaylor] at hm
  exact hm

end Feit.HigherBSingletonOriginalOmegaR55
