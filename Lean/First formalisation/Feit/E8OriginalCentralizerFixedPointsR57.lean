import Feit.ConnectedCentralizerFiniteModelStatementR56
import Feit.GroupSchemeNormTransportR12
import Feit.EndomorphismFixedPeriodR11

/-! Attach the SAME full scheme centralizer and its actual inclusion to the
literal finite centralizer intersection. No second Lang witness, algebraic
centralizer, finite Carter model or character parametrization is selected.
The point-map square is inherited from the given scheme square. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalCentralizerFixedPointsR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open ConnectedCentralizerFiniteModelStatementR56 GroupSchemeNormTransportR12

private theorem exists_fixed_range_equiv
    {A B : Type*} [Group A] [Group B]
    (j : A →* B) (hinj : Function.Injective j)
    (D : Subgroup B) (hrange : j.range = D)
    (tau : A →* A) (sigma : B →* B)
    (hs : Function.Semiconj j tau sigma) (f : ℕ) :
    ∃ q : EndomorphismFixedPeriodR11.fixed tau f ≃*
        ↥(D ⊓ EndomorphismFixedPeriodR11.fixed sigma f),
      ∀ x, (q x : B) = j (x : A) := by
  let q : EndomorphismFixedPeriodR11.fixed tau f →*
      ↥(D ⊓ EndomorphismFixedPeriodR11.fixed sigma f) :=
    { toFun := fun x => ⟨j x.val, by
        constructor
        · rw [← hrange]
          exact ⟨x.val, rfl⟩
        · change sigma^[f] (j x.val) = j x.val
          exact ((hs.iterate_right f) x.val).symm.trans (congrArg j x.property)⟩
      map_one' := Subtype.ext j.map_one
      map_mul' := fun x y => Subtype.ext (j.map_mul x.val y.val) }
  have hqi : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    exact hinj (congrArg Subtype.val h)
  have hqs : Function.Surjective q := by
    intro y
    have hy : y.val ∈ j.range := hrange.symm ▸ y.property.1
    obtain ⟨x, hx⟩ := hy
    have hfixed : tau^[f] x = x := by
      apply hinj
      calc
        j (tau^[f] x) = sigma^[f] (j x) := (hs.iterate_right f) x
        _ = y.val := by rw [hx]; exact y.property.2
        _ = j x := hx.symm
    exact ⟨⟨x, hfixed⟩, Subtype.ext hx⟩
  exact ⟨MulEquiv.ofBijective q ⟨hqi, hqs⟩, fun _ => rfl⟩

/-- The literal H-point inclusion is the actual centralizer isomorphism on
every iterate-fixed group. The all-test-scheme centralizer property supplies
surjectivity, and closed immersion reflects fixedness through the SAME map.
This works at f=0 too; finiteness for positive f belongs to the finite model. -/
theorem exists_fixed_centralizer_equiv
    (K : Type) [Field K]
    (Galg H : Grp (Over (Spec (CommRingCat.of K))))
    (sigmaG : End Galg) (tau : End H) (i : H ⟶ Galg)
    (hi : IsClosedImmersion i.hom.hom.left)
    {G : Type} [Group G]
    (eG : (base K ⟶ Galg.X) ≃* G) (sigma : G →* G)
    (hforward : ∀ x, eG (pointEnd K sigmaG x) = sigma (eG x))
    (t : G) (hc : IsCentralizer K Galg H (eG.symm t) i)
    (htau : tau ≫ i = i ≫ sigmaG) (f : ℕ) :
    ∃ q : EndomorphismFixedPeriodR11.fixed (pointEnd K tau) f ≃*
        ↥(Subgroup.centralizer ({t} : Set G) ⊓
          EndomorphismFixedPeriodR11.fixed sigma f),
      ∀ x, (q x : G) = eG (pointMap K i x.val) := by
  letI := hi
  letI : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  let j : (base K ⟶ H.X) →* G := eG.toMonoidHom.comp (pointMap K i)
  have hinj : Function.Injective j := by
    intro x y h
    exact (cancel_mono i.hom.hom).mp (eG.injective h)
  have hbase : baseMap K (base K) = 𝟙 (base K) := by
    apply Over.OverMorphism.ext
    rfl
  have hrange : j.range = Subgroup.centralizer ({t} : Set G) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hcomm : Commute (pointMap K i x) (baseMap K (base K) ≫ eG.symm t) := by
        apply (hc (base K) (pointMap K i x)).mpr
        refine ⟨x, rfl, ?_⟩
        intro z hz
        exact (cancel_mono i.hom.hom).mp hz
      rw [hbase, Category.id_comp] at hcomm
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      have he := (hcomm.map eG.toMonoidHom).eq
      change eG (pointMap K i x) * eG (eG.symm t) =
        eG (eG.symm t) * eG (pointMap K i x) at he
      rw [eG.apply_symm_apply] at he
      exact he
    · intro hy
      have hcomm : Commute (eG.symm y) (baseMap K (base K) ≫ eG.symm t) := by
        rw [hbase, Category.id_comp]
        exact (show Commute y t from Subgroup.mem_centralizer_singleton_iff.mp hy).map
          eG.symm.toMonoidHom
      obtain ⟨x, hx, _⟩ := (hc (base K) (eG.symm y)).mp hcomm
      refine ⟨x, ?_⟩
      change eG (x ≫ i.hom.hom) = y
      rw [hx, eG.apply_symm_apply]
  have hs : Function.Semiconj j (pointEnd K tau) sigma := by
    intro x
    change eG (pointMap K i (pointEnd K tau x)) = sigma (eG (pointMap K i x))
    rw [point_intertwines K i tau sigmaG htau x, hforward]
  exact exists_fixed_range_equiv j hinj _ hrange (pointEnd K tau) sigma hs f

end Feit.E8OriginalCentralizerFixedPointsR57
