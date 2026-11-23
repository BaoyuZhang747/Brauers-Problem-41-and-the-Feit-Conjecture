import Feit.CarterOriginalSupportR16
import Feit.CarterRankOneLocalIndexR19
import Feit.LinearCharacters
import Mathlib.Tactic.Group

/-! Fusion of the SAME principal Borel line in its actual simple parabolic.
Pair stability supplies the Levi-line equality, original support overlap
controls the radical, and the proved two-cell decomposition supplies coverage.
No fusion, finite-torus inversion, SL2 map, or extension is an input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalLineFusionR20
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15

private theorem line_of_two_cells {G A : Type*} [Group G] [CommGroup A]
    (H : Subgroup G) (chi : H →* A) (n : G)
    (hn : ∀ x : H, ∀ hx : n⁻¹ * (x : G) * n ∈ H,
      chi ⟨n⁻¹ * (x : G) * n, hx⟩ = chi x)
    (g : G) (hg : g ∈ H ∨ ∃ p q : H, g = (p : G) * n * q)
    (x : H) (hx : g⁻¹ * (x : G) * g ∈ H) :
    chi ⟨g⁻¹ * (x : G) * g, hx⟩ = chi x := by
  rcases hg with hg | ⟨p, q, rfl⟩
  · let a : H := ⟨g, hg⟩
    change chi (a⁻¹ * x * a) = chi x
    simp [map_mul, mul_comm]
  · let y : H := ⟨((p : G) * n * q)⁻¹ * (x : G) * ((p : G) * n * q), hx⟩
    let x' : H := p⁻¹ * x * p
    let z : H := q * y * q⁻¹
    have hz : (z : G) = n⁻¹ * (x' : G) * n := by
      change (q : G) * (((p : G) * n * q)⁻¹ * (x : G) *
        ((p : G) * n * q)) * (q : G)⁻¹ =
          n⁻¹ * ((p : G)⁻¹ * (x : G) * p) * n
      group
    have hzmem : n⁻¹ * (x' : G) * n ∈ H := hz ▸ z.property
    have he : (⟨n⁻¹ * (x' : G) * n, hzmem⟩ : H) = z :=
      Subtype.ext hz.symm
    have hh := hn x' hzmem
    rw [he] at hh
    change chi (q * y * q⁻¹) = chi (p⁻¹ * x * p) at hh
    change chi y = chi x
    simpa [map_mul, mul_comm, mul_left_comm, mul_assoc] using hh

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN hproduct in
theorem parabolic_empty : C.parabolic b ∅ = D.B := by
  rw [RootCoordinates.parabolic, CarterTorusPCoreR15.levi_empty C,
    CarterBruhatCellCardinalityR19.radical_empty C hBN hproduct]
  apply le_antisymm (sup_le inf_le_left hBN.U_le_B)
  intro x hx
  obtain ⟨u, t, ht⟩ := hBN.split_product ⟨x, hx⟩
  change x = (u : G) * (t : G) at ht
  rw [ht]
  exact (D.T ⊔ D.U).mul_mem
    ((show D.U ≤ D.T ⊔ D.U from le_sup_right) u.property)
    ((show D.T ≤ D.T ⊔ D.U from le_sup_left) t.property)

def borelLine (lam : C.levi ∅ →* ℂˣ) : C.parabolic b ∅ →* ℂˣ :=
  lam.comp (hgeo.full ∅ (Finset.empty_subset _)).projection

include hBN hproduct hroot pin in
theorem representative_fusion (lam : C.levi ∅ →* ℂˣ) (w : D.W)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam) w)
    (x : C.parabolic b ∅)
    (hx : (C.representative w)⁻¹ * (x : G) * C.representative w ∈
      C.parabolic b ∅) :
    borelLine C hgeo lam
      ⟨(C.representative w)⁻¹ * (x : G) * C.representative w, hx⟩ =
        borelLine C hgeo lam x := by
  let hs := hgeo.full ∅ (Finset.empty_subset b.support)
  letI := hs.normal
  let n := C.representative w
  let hn := CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot
    ∅ (linearCharacterRepresentation lam) w hpair
  obtain ⟨t, u, htu⟩ := hs.product x
  let t' := inverseLeviAction (C.levi ∅) n hn t
  let y : C.parabolic b ∅ := ⟨n⁻¹ * (x : G) * n, hx⟩
  let v : G := n⁻¹ * (u : G) * n
  have ht' : (t' : G) = n⁻¹ * (t : G) * n :=
    inverseLeviAction_val _ _ _ _
  have hy : (y : G) = (t' : G) * v := by
    change n⁻¹ * (x : G) * n = (t' : G) * v
    rw [htu, ht']
    dsimp only [v]
    group
  have hvP : v ∈ C.parabolic b ∅ := by
    have hv : v = (t' : G)⁻¹ * (y : G) := by
      rw [hy]
      group
    rw [hv]
    exact (C.parabolic b ∅).mul_mem
      ((C.parabolic b ∅).inv_mem
        ((show C.levi ∅ ≤ C.parabolic b ∅ from le_sup_left) t'.property)) y.property
  have hvU : v ∈ C.radical b ∅ := by
    apply CarterOriginalSupportR16.stable_overlap C hBN hproduct hroot hgeo pin
      ∅ (Finset.empty_subset _) w hpair.1
    refine ⟨?_, hvP⟩
    refine ⟨(u : G), u.property, ?_⟩
    change n⁻¹ * (u : G) * (n⁻¹)⁻¹ = n⁻¹ * (u : G) * n
    rw [inv_inv]
  let u' : C.radical b ∅ := ⟨v, hvU⟩
  have hxproj : hs.projection x = t := by
    exact ParabolicLeviProjectionR13.projection_of_factor _ _ _ _ _
      hs.disjoint hs.product x t u htu
  have hyproj : hs.projection y = t' := by
    exact ParabolicLeviProjectionR13.projection_of_factor _ _ _ _ _
      hs.disjoint hs.product y t' u' hy
  have hchar := CarterPairCoefficientR15.character_fixed C hBN hroot
    ∅ (linearCharacterRepresentation lam) w hpair t
  have hline : lam t' = lam t := by
    apply Units.ext
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character t' =
      (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character t at hchar
    simpa only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using hchar
  change lam (hs.projection y) = lam (hs.projection x)
  rw [hyproj, hxproj]
  exact hline

include hBN hproduct hroot pin in
theorem simple_parabolic_fusion (lam : C.levi ∅ →* ℂˣ) (i : b.support)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (C.coxeter.simple i))
    (g : C.parabolic b {i.val}) (x : C.parabolic b ∅)
    (hx : (g : G)⁻¹ * (x : G) * (g : G) ∈ C.parabolic b ∅) :
    borelLine C hgeo lam ⟨(g : G)⁻¹ * (x : G) * (g : G), hx⟩ =
      borelLine C hgeo lam x := by
  apply line_of_two_cells (C.parabolic b ∅) (borelLine C hgeo lam)
    (C.representative (C.coxeter.simple i))
    (representative_fusion C hBN hproduct hroot hgeo pin lam
      (C.coxeter.simple i) hpair) (g : G) ?_ x hx
  rcases CarterRankOneBruhatCellsR19.two_cells C hBN hproduct hroot i g with
    hg | ⟨a, d, hd⟩
  · exact Or.inl ((parabolic_empty C hBN hproduct).symm ▸ hg)
  · refine Or.inr ⟨⟨a, ?_⟩, ⟨d, ?_⟩, hd⟩
    · exact (parabolic_empty C hBN hproduct).symm ▸ a.property
    · exact (parabolic_empty C hBN hproduct).symm ▸ d.property

end Feit.CarterPrincipalLineFusionR20
