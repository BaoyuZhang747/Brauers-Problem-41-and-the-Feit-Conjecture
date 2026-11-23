import Feit.E8FiveOriginalCentralizerRestrictionR56
import Feit.GroupSchemeImageNormalizerR8

/-! A necessary original scheme-level transport, and the exact typed projection
of the ALREADY REGISTERED E8ADD-S1 connectedness clause at a FIXED original
model. There is no inhabitant of that source projection in this module.

At use, Galg must be the actual connected reductive E8 model, T its actual
maximal torus, eG its actual geometric-point identification, with the same
root interpretation and trivial kernel of the simply connected derived
cover. Those are original source-applicability obligations, not consequences
of an arbitrary group equivalence or a newly introduced admissibility flag.
The source predicate is uniform over every original torus parameter; it
contains no conjugator, Lang solution, rational transporter or finite model.

The proof uses full centralizer functors on ALL test schemes, not equality
of geometric-point subgroups. Closed factors give actual group-scheme maps.
The inverse maps and their ambient square are proved before connectedness
is transported along the underlying scheme isomorphism. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalCentralizerTransportR56
open AlgebraicSchemeActionR8 ConnectedCentralizerFiniteModelStatementR56

/-- A source projection at the fixed original E8 model, not a universal
theorem for arbitrary groups. The source/model interpretation is mandatory
at application. No finite-order assertion for every torus point is made. -/
def OriginalTorusCentralizerConnectedness
    (K : Type) [Field K] [IsAlgClosed K]
    (G : Type) [Group G] (T : Subgroup G)
    (Galg : Grp (Over (Spec (CommRingCat.of K))))
    (eG : (base K ⟶ Galg.X) ≃* G) : Prop :=
  ∀ (s : T) (H : Grp (Over (Spec (CommRingCat.of K)))) (i : H ⟶ Galg),
    IsClosedImmersion i.hom.hom.left →
    IsCentralizer K Galg H (eG.symm s.val) i → ConnectedSpace H.X.left

private theorem exists_centralizer_map
    (K : Type) [Field K]
    (G G' H H' : Grp (Over (Spec (CommRingCat.of K))))
    (f : G ⟶ G') (s : base K ⟶ G.X) (t : base K ⟶ G'.X)
    (i : H ⟶ G) (j : H' ⟶ G')
    (hi : IsClosedImmersion i.hom.hom.left)
    (hj : IsClosedImmersion j.hom.hom.left)
    (hci : IsCentralizer K G H s i) (hcj : IsCentralizer K G' H' t j)
    (hst : s ≫ f.hom.hom = t) :
    ∃ g : H ⟶ H', g ≫ j = i ≫ f := by
  letI := hi
  letI : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  have hc : Commute i.hom.hom (baseMap K H.X ≫ s) := by
    apply (hci H.X i.hom.hom).mpr
    refine ⟨𝟙 H.X, by simp, ?_⟩
    intro y hy
    apply (cancel_mono i.hom.hom).mp
    simpa only [Category.id_comp] using hy
  let post : (H.X ⟶ G.X) →* (H.X ⟶ G'.X) :=
    { toFun := fun x => x ≫ f.hom.hom
      map_one' := MonObj.one_comp _
      map_mul' := fun x y => MonObj.mul_comp x y _ }
  have hc' := hc.map post
  change Commute (i.hom.hom ≫ f.hom.hom)
    ((baseMap K H.X ≫ s) ≫ f.hom.hom) at hc'
  rw [Category.assoc, hst] at hc'
  obtain ⟨g, hg, _⟩ := (hcj H.X (i.hom.hom ≫ f.hom.hom)).mp hc'
  have hk : j.hom.hom.left.ker ≤ (i ≫ f).hom.hom.left.ker := by
    have hleft := congrArg (fun a => a.left) hg
    change g.left ≫ j.hom.hom.left = (i ≫ f).hom.hom.left at hleft
    rw [← hleft]
    exact Scheme.Hom.le_ker_comp g.left j.hom.hom.left
  exact ⟨ClosedGroupSchemeFactorR8.lift K j (i ≫ f) hj hk,
    ClosedGroupSchemeFactorR8.lift_fac K j (i ≫ f) hj hk⟩

/-- The two full scheme centralizers are isomorphic along the GIVEN ambient
isomorphism and parameter identity, with the exact inclusion square. -/
theorem exists_centralizer_iso
    (K : Type) [Field K]
    (G G' H H' : Grp (Over (Spec (CommRingCat.of K))))
    (a : G ≅ G') (s : base K ⟶ G.X) (t : base K ⟶ G'.X)
    (i : H ⟶ G) (j : H' ⟶ G')
    (hi : IsClosedImmersion i.hom.hom.left)
    (hj : IsClosedImmersion j.hom.hom.left)
    (hci : IsCentralizer K G H s i) (hcj : IsCentralizer K G' H' t j)
    (hst : s ≫ a.hom.hom.hom = t) :
    ∃ e : H ≅ H', e.hom ≫ j = i ≫ a.hom := by
  letI := hi
  letI := hj
  letI : Mono i := GroupSchemeImageAutomorphismR8.inclusion_mono K i
  letI : Mono j := GroupSchemeImageAutomorphismR8.inclusion_mono K j
  have hts : t ≫ a.inv.hom.hom = s := by
    rw [← hst]
    have hcomp : a.hom.hom.hom ≫ a.inv.hom.hom = 𝟙 G.X :=
      congrArg (fun f : G ⟶ G => f.hom.hom) a.hom_inv_id
    rw [Category.assoc, hcomp, Category.comp_id]
  obtain ⟨f, hf⟩ := exists_centralizer_map K G G' H H' a.hom s t i j hi hj hci hcj hst
  obtain ⟨g, hg⟩ := exists_centralizer_map K G' G H' H a.inv t s j i hj hi hcj hci hts
  have hfg : f ≫ g = 𝟙 H := by
    apply (cancel_mono i).mp
    calc
      (f ≫ g) ≫ i = f ≫ (g ≫ i) := Category.assoc _ _ _
      _ = f ≫ (j ≫ a.inv) := by rw [hg]
      _ = (f ≫ j) ≫ a.inv := (Category.assoc _ _ _).symm
      _ = (i ≫ a.hom) ≫ a.inv := by rw [hf]
      _ = (𝟙 H) ≫ i := by simp only [Category.assoc, a.hom_inv_id, Category.comp_id, Category.id_comp]
  have hgf : g ≫ f = 𝟙 H' := by
    apply (cancel_mono j).mp
    calc
      (g ≫ f) ≫ j = g ≫ (f ≫ j) := Category.assoc _ _ _
      _ = g ≫ (i ≫ a.hom) := by rw [hf]
      _ = (g ≫ i) ≫ a.hom := (Category.assoc _ _ _).symm
      _ = (j ≫ a.inv) ≫ a.hom := by rw [hg]
      _ = (𝟙 H') ≫ j := by simp only [Category.assoc, a.inv_hom_id, Category.comp_id, Category.id_comp]
  exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

/-- Apply the original all-torus connectedness clause at the SAME s, then
transport through the actual inner scheme isomorphism for the SAME b.
The target centralizer is prescribed; no new Lang or rational point is chosen. -/
theorem connected_original_conjugate
    (hsource : PrimeToCharacteristicCentralizerStatement)
    (K : Type) [Field K] [IsAlgClosed K]
    (G : Type) [Group G] (T : Subgroup G)
    (Galg : Grp (Over (Spec (CommRingCat.of K))))
    (eG : (base K ⟶ Galg.X) ≃* G)
    (hfinite : LocallyOfFiniteType Galg.X.hom) (hqc : QuasiCompact Galg.X.hom)
    (haffine : IsAffine Galg.X.left) (hreduced : AlgebraicGeometry.IsReduced Galg.X.left)
    (hconnected : OriginalTorusCentralizerConnectedness K G T Galg eG)
    (s : T) (hs : orderOf s = 5) (hfive : (5 : K) ≠ 0) (b : G)
    (H : Grp (Over (Spec (CommRingCat.of K)))) (i : H ⟶ Galg)
    (hi : IsClosedImmersion i.hom.hom.left)
    (hc : IsCentralizer K Galg H (eG.symm (b * (s : G) * b⁻¹)) i) :
    ConnectedSpace H.X.left := by
  have hpowT := pow_orderOf_eq_one s
  rw [hs] at hpowT
  have hpowG : (s : G) ^ 5 = 1 := by
    exact congrArg Subtype.val hpowT
  have hpow : eG.symm (s : G) ^ 5 = 1 := by
    simpa only [map_pow, map_one] using congrArg eG.symm hpowG
  obtain ⟨Hs, is, his, _hred, hcs⟩ :=
    hsource K Galg hfinite hqc haffine hreduced (eG.symm (s : G)) 5 (by decide) hfive hpow
  let a := GroupSchemeImageNormalizerR8.innerIso K Galg (eG.symm b)
  have hpoint : eG.symm (s : G) ≫ a.hom.hom.hom =
      eG.symm (b * (s : G) * b⁻¹) := by
    change eG.symm (s : G) ≫
      (GroupSchemeImageNormalizerR8.innerIso K Galg (eG.symm b)).hom.hom.hom = _
    have hbase : baseMap K (base K) = 𝟙 (base K) := by
      apply Over.OverMorphism.ext
      rfl
    rw [GroupSchemeImageNormalizerR8.inner_point, hbase, Category.id_comp]
    simp only [map_mul, map_inv]
  obtain ⟨e, _he⟩ := exists_centralizer_iso K Galg Galg Hs H a
    (eG.symm (s : G)) (eG.symm (b * (s : G) * b⁻¹)) is i his hi hcs hc hpoint
  letI : ConnectedSpace Hs.X.left := hconnected s Hs is his hcs
  exact (Scheme.Hom.homeomorph (GroupSchemeImageAutomorphismR8.schemeIso K e).hom).connectedSpace_iff.mp inferInstance

end Feit.E8OriginalCentralizerTransportR56
