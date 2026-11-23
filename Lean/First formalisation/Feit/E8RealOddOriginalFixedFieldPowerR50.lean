import Feit.E8RealOddOriginalAutGeometryR50

/-! The original negative fixed model gives the non-split field power.
The inclusion intertwines the actual positive field maps. The equation
Int(n^-1) Fq(x)=x then gives phi^f=conj(n) on that SAME finite group.
No period-f assertion about phi, chosen complement or new Lang witness. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalFixedFieldPowerR50

variable {S G : Type*} [Group S] [Group G]

theorem original_field_power_square (j : S →* G) (phi : MulAut S)
    (Fp : MulAut G) (hfield : ∀ x, j (phi x) = Fp (j x)) (f : ℕ) (x : S) :
    j ((phi ^ f) x) = (Fp ^ f) (j x) := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [pow_succ', MulAut.mul_apply, hfield, ih, pow_succ', MulAut.mul_apply]

theorem original_fixed_model_power (j : S →* G) (hj : Function.Injective j)
    (phi : MulAut S) (Fp : MulAut G)
    (hfield : ∀ x, j (phi x) = Fp (j x))
    (f : ℕ) (n : S)
    (hfixed : ∀ x : S, (j n)⁻¹ * (Fp ^ f) (j x) * j n = j x) :
    phi ^ f = MulAut.conj n := by
  apply MulEquiv.ext
  intro x
  apply hj
  rw [original_field_power_square j phi Fp hfield f x]
  change (Fp ^ f) (j x) = j (n * x * n⁻¹)
  rw [map_mul, map_mul, map_inv]
  calc
    (Fp ^ f) (j x) = j n * ((j n)⁻¹ * (Fp ^ f) (j x) * j n) * (j n)⁻¹ := by group
    _ = j n * j x * (j n)⁻¹ := by rw [hfixed]

theorem original_given_geometry_from_fixed_model [Finite S] [IsSimpleGroup S]
    (hnonabelian : ¬ IsMulCommutative S) (j : S →* G) (hj : Function.Injective j)
    (M : Subgroup S) (hM : M < ⊤) (phi : MulAut S)
    (hstable : ∀ s, phi s ∈ M ↔ s ∈ M)
    (Fp : MulAut G) (hfield : ∀ x, j (phi x) = Fp (j x))
    (f : ℕ) (horder : orderOf (outerAutomorphismMap S phi) = f)
    (n : S) (hn : n ∈ M)
    (hfixed : ∀ x : S, (j n)⁻¹ * (Fp ^ f) (j x) * j n = j x)
    (hgen : Subgroup.zpowers (outerAutomorphismMap S phi) = ⊤)
    (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S)) :
    MatchedPairGeometry ((innerAutomorphisms S).subgroupOf
      (CharacterExtensions.quotientPreimage (innerAutomorphisms S) E0))
      ((NormalizerCyclicQuotientR14.carrier (M.map (MulAut.conj : S →* MulAut S)) phi).subgroupOf
        (CharacterExtensions.quotientPreimage (innerAutomorphisms S) E0)) :=
  E8RealOddOriginalAutGeometryR50.original_given_outer_geometry
    hnonabelian M hM phi hstable f horder n hn
    (original_fixed_model_power j hj phi Fp hfield f n hfixed) hgen E0

set_option pp.maxSteps 20000 in
#check original_field_power_square
set_option pp.maxSteps 20000 in
#check original_fixed_model_power
set_option pp.maxSteps 20000 in
#check original_given_geometry_from_fixed_model
end Feit.E8RealOddOriginalFixedFieldPowerR50
