import Feit.OddDOriginalSpinRadicalProperR58
import Feit.OddDOriginalBoundaryCoordinatesR57
import Feit.SelectorStabilizerGeometryR2

/-! The actual Spin radical and prescribed character in the original Case-B family.

The regular embedding constructs the map from fixed Spin points to the GIVEN N.
Its radical image and the literal prescribed-psi trace formula identify only the
base pair. The existing original conjugation action propagates degree, value
field and properness to every pair. No arbitrary equivalence, theta field,
noncentrality or properness conclusion is supplied. The original root/Gram/F
interpretation and finite-centre source apply only at the designated model.
The final canonical-beta caller and its remaining original inputs are separate. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalSpinFamilyR58
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open CenteredJordanSumR2 OddDOriginalOrthogonalOddChainsR58

variable {H T G : Type} [Group H] [CommGroup T] [Group G]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel j, (FH.prodMap FT) z = z)

/-- The SAME rational Spin inclusion in the original regular quotient. -/
def rationalSpin : fixedSpin FH →* targetFixed (diagonalKernel j) (FH.prodMap FT) hf where
  toFun h := ⟨OddDOriginalBoundaryCoordinatesR57.spin j h.val, by
    change QuotientGroup.mk' (diagonalKernel j) (FH h.val, FT 1) =
      QuotientGroup.mk' (diagonalKernel j) (h.val, 1)
    rw [show FH h.val = h.val from h.property, map_one]⟩
  map_one' := by apply Subtype.ext; exact map_one (OddDOriginalBoundaryCoordinatesR57.spin j)
  map_mul' h k := by
    apply Subtype.ext
    exact map_mul (OddDOriginalBoundaryCoordinatesR57.spin j) h.val k.val

private theorem rationalSpin_range : (rationalSpin j FH FT hf).range = spinImage j FH FT hf := rfl

private theorem rationalSpin_injective (hj : Function.Injective j) :
    Function.Injective (rationalSpin j FH FT hf) := by
  intro a b he
  apply Subtype.ext
  exact OddDOriginalBoundaryCoordinatesR57.spin_injective j hj (congrArg Subtype.val he)

variable (N : Subgroup G)
  (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
  (hN : N = (spinImage j FH FT hf).comap model.toMonoidHom)

/-- The regular embedding and its original image equation construct the map to N. -/
def spinIntoN : fixedSpin FH →* N where
  toFun h := ⟨model.symm (rationalSpin j FH FT hf h), by
    rw [hN]
    change model (model.symm (rationalSpin j FH FT hf h)) ∈ spinImage j FH FT hf
    rw [model.apply_symm_apply, ← rationalSpin_range]
    exact ⟨h, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change model.symm (rationalSpin j FH FT hf 1) = 1
    simp only [map_one]
  map_mul' a b := by
    apply Subtype.ext
    change model.symm (rationalSpin j FH FT hf (a * b)) =
      model.symm (rationalSpin j FH FT hf a) * model.symm (rationalSpin j FH FT hf b)
    simp only [map_mul]

private theorem spinIntoN_bijective (hj : Function.Injective j) :
    Function.Bijective (spinIntoN j FH FT hf N model hN) := by
  constructor
  · intro a b he
    apply rationalSpin_injective j FH FT hf hj
    apply model.symm.injective
    exact congrArg Subtype.val he
  · intro n
    have hn : model n.val ∈ spinImage j FH FT hf := by
      exact (congrArg (fun V : Subgroup G => n.val ∈ V) hN).mp n.property
    rw [← rationalSpin_range j FH FT hf] at hn
    obtain ⟨h, hh⟩ := hn
    refine ⟨h, Subtype.ext ?_⟩
    change model.symm (rationalSpin j FH FT hf h) = n.val
    rw [hh, model.symm_apply_apply]

/-- This equivalence is derived from the literal regular-embedding maps. -/
def spinEquivN (hj : Function.Injective j) : fixedSpin FH ≃* N :=
  MulEquiv.ofBijective (spinIntoN j FH FT hf N model hN)
    (spinIntoN_bijective j FH FT hf N model hN hj)

variable {Pair : Type*} (U : Pair → Subgroup N) (p0 : Pair) (Ubar : Subgroup H)
  (hUbase : U p0 = (originalU FH Ubar).map (spinIntoN j FH FT hf N model hN))

/-- The original radical-to-base-pair map, along the constructed Spin inclusion. -/
def baseRadicalMap : originalU FH Ubar →* U p0 where
  toFun u := ⟨spinIntoN j FH FT hf N model hN u.val, by
    rw [hUbase]
    exact ⟨u.val, u.property, rfl⟩⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ _ _

private theorem baseRadicalMap_bijective (hj : Function.Injective j) :
    Function.Bijective (baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase) := by
  constructor
  · intro a b he
    apply Subtype.ext
    apply (spinIntoN_bijective j FH FT hf N model hN hj).1
    exact congrArg Subtype.val he
  · intro u
    have hu : u.val ∈ (originalU FH Ubar).map (spinIntoN j FH FT hf N model hN) :=
      (congrArg (fun V : Subgroup N => u.val ∈ V) hUbase).mp u.property
    obtain ⟨v, hv, he⟩ := hu
    exact ⟨⟨v,hv⟩, Subtype.ext he⟩

variable {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (a : S → Fq)
  (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
  (Pbar : Subgroup H)
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (r : ℕ) (x : Fin r → K → H)
  (y : Fin r → K → (ChainMatrix (F := K) lengths)ˣ) (c : Fin r → K)
  (hroot : OriginalRootInput lengths a ha hodd FH Pbar Ubar piK piF r x y c)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1)
  (htwo : (2 : Fq) ≠ 0) (n : ℕ) (hn : 5 ≤ n)
  (hdim : ∑ s, lengths s = 2 * n)
  (hmult : ∀ d, (Finset.univ.filter (fun s => lengths s = d)).card ≤ 2)

include hroot hpsi htwo hn hdim hmult in
/-- On the SAME original pair orbit, the prescribed trace formula yields degree
one and CFp, while the actual radical and finite centre yield properness. -/
theorem original_family_properties [Finite G] [N.Normal]
    [Group.IsPerfect N] [IsSimpleGroup (N ⧸ Subgroup.center N)]
    (hj : Function.Injective j)
    (hcentre : OriginalFiniteCentreInput p FH)
    (theta : ∀ q, Irr (U q))
    (Xmatrix : ChainMatrix (F := Fq) lengths)
    (hX : Xmatrix = shiftOperator lengths Fq)
    (hformula : ∀ u : originalU FH Ubar,
      theta p0 (baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase u) =
        psi (Algebra.trace (ZMod p) Fq (Matrix.trace
          (Xmatrix * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
            (piF u.val).val))))
    [MulAction G Pair]
    (eU : ∀ (g : G) (q : Pair), U q ≃* U (g • q))
    (hU : ∀ g q (u : U q), (eU g q u : N) = (MulAut.conjNormal g) (u : N))
    (htheta : ∀ g q (u : U q), theta (g • q) (eU g q u) = theta q u)
    (hbaseOrbit : ∀ q : Pair, ∃ g : G, g • p0 = q) :
    ∀ q : Pair,
      (theta q).degree = 1 ∧
      (theta q).field = cyclotomicField p ∧
      SelectorStabilizerGeometryR2.originalLower (U q) (theta q) < ⊤ := by
  let f := baseRadicalMap j FH FT hf N model hN U p0 Ubar hUbase
  have hfb := baseRadicalMap_bijective j FH FT hf N model hN U p0 Ubar hUbase hj
  have hvalue (u : originalU FH Ubar) :
      theta p0 (f u) =
        (OddDOriginalSpinRadicalThetaR58.theta lengths a ha hodd FH Pbar Ubar
          piK piF r x y c hroot p psi u : ℂ) :=
    (hformula u).trans (OddDOriginalSpinRadicalThetaR58.theta_apply lengths a ha hodd
      FH Pbar Ubar piK piF r x y c hroot p psi htwo Xmatrix hX u).symm
  have hbaseone : theta p0 1 = 1 := by
    simpa only [map_one, Units.val_one] using hvalue 1
  have hbasefield : (theta p0).field = cyclotomicField p := by
    change characterField (theta p0 : U p0 → ℂ) = _
    rw [← characterField_comp_eq_of_surjective (theta p0 : U p0 → ℂ) f hfb.2]
    have heq : (theta p0 : U p0 → ℂ) ∘ f =
        fun u => (OddDOriginalSpinRadicalThetaR58.theta lengths a ha hodd FH Pbar Ubar
          piK piF r x y c hroot p psi u : ℂ) := funext hvalue
    rw [heq]
    exact OddDOriginalSpinRadicalThetaR58.theta_field lengths a ha hodd FH Pbar Ubar
      piK piF r x y c hroot p psi hpsi htwo n hn hdim hmult
  have hpbase : IsPGroup p (U p0) :=
    (originalU_isPGroup lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot p).of_surjective f hfb.2
  have hnbase : ¬U p0 ≤ Subgroup.center N := by
    intro hc
    apply originalU_noncentral lengths a ha hodd FH Pbar Ubar piK piF r x y c hroot p
      hcentre htwo n hn hdim hmult
    intro u hu
    apply Subgroup.mem_center_iff.mpr
    intro v
    apply (spinIntoN_bijective j FH FT hf N model hN hj).1
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp (hc (f ⟨u,hu⟩).property)
      (spinIntoN j FH FT hf N model hN v)
  intro q
  obtain ⟨g, rfl⟩ := hbaseOrbit q
  have hone : theta (g • p0) 1 = 1 := by
    simpa only [map_one] using (htheta g p0 1).trans hbaseone
  have hdegree : (theta (g • p0)).degree = 1 := by
    exact_mod_cast (Irr.apply_one (theta (g • p0))).symm.trans hone
  have hfield : (theta (g • p0)).field = cyclotomicField p := by
    change characterField (theta (g • p0) : U (g • p0) → ℂ) = _
    rw [← characterField_comp_eq_of_surjective
      (theta (g • p0) : U (g • p0) → ℂ) (eU g p0) (eU g p0).surjective]
    have heq : (theta (g • p0) : U (g • p0) → ℂ) ∘ eU g p0 =
        (theta p0 : U p0 → ℂ) := funext (htheta g p0)
    rw [heq]
    exact hbasefield
  have hp : IsPGroup p (U (g • p0)) := hpbase.of_equiv (eU g p0)
  have hnc : ¬U (g • p0) ≤ Subgroup.center N := by
    intro hc
    apply hnbase
    intro u hu
    apply Subgroup.mem_center_iff.mpr
    intro v
    apply (MulAut.conjNormal g).injective
    rw [map_mul, map_mul, ← hU g p0 ⟨u,hu⟩]
    exact Subgroup.mem_center_iff.mp (hc (eU g p0 ⟨u,hu⟩).property)
      (MulAut.conjNormal g v)
  exact ⟨hdegree, hfield, CentralSimplePSubgroupNormalizerR2.pair_stabilizer_lt_top
    (U (g • p0)) (theta (g • p0)) p hp hnc⟩

end Feit.OddDOriginalSpinFamilyR58
