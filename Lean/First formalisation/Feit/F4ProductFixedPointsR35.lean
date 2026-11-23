import Feit.F4ProductCyclePointsR35
import Mathlib.Data.Fin.Rev

/-! First-coordinate identification of the actual original product fixed
group. Reverse the point coordinates only to reuse the existing skew fixed
coordinate theorem; no inverse of delta is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.F4ProductFixedPointsR35
open AlgebraicSchemeActionR8 GroupSchemeProductNormalizerR8 GroupSchemeFixedPointActionR8
open CyclicEndomorphismFixedR8 (product)
open F4ProductCycleR35 F4ProductCyclePointsR35 CategoricalSkewRotationR8
open SkewEndomorphismNaturalityR8
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {G : Grp (Over (Spec (CommRingCat.of k)))} (delta : End G) (r : ℕ)

theorem product_mono {U : Grp (Over (Spec (CommRingCat.of k)))}
    (i : U ⟶ G) [Mono i.hom.hom] : Mono (productMap i (r+1)).hom.hom := by
  constructor
  intro Z f g h
  apply underlying_hom_ext k (Fin (r+1)) (fun _ => U)
  intro j
  apply (cancel_mono i.hom.hom).mp
  have hp := congrArg (fun w : product U (r+1) ⟶ G => w.hom.hom)
    (productMap_projection i (r+1) j)
  simp only [Grp.comp_hom_hom] at hp
  have hh := congrArg (fun w => w ≫ (Pi.π (fun _ : Fin (r+1) => G) j).hom.hom) h
  rw [Category.assoc, Category.assoc, hp] at hh
  exact (Category.assoc _ _ _).trans (hh.trans (Category.assoc _ _ _).symm)

theorem point_iteration (m : ℕ) (x : base k ⟶ G.X) :
    (pointEnd k delta)^[m] x = x ≫ (delta^m).hom.hom := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, End.one_def, Grp.id_hom_hom, Category.comp_id]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change (x ≫ (delta^m).hom.hom) ≫ delta.hom.hom = _
    simp only [pow_succ', End.mul_def, Grp.comp_hom_hom, Category.assoc]

theorem fixed_coordinates (x : base k ⟶ (product G (r+1)).X)
    (hx : x ≫ (frobenius G delta r).hom.hom = x) (j : Fin (r+1)) :
    pointProjection k (Fin (r+1)) (fun _ => G) j x =
      pointProjection k (Fin (r+1)) (fun _ => G) 0 x ≫
        (delta^(r+1-j.val)).hom.hom := by
  let q : Fin (r+1) → (base k ⟶ G.X) :=
    fun l => pointProjection k (Fin (r+1)) (fun _ => G) l x
  have hlast : pointEnd k delta (q 0) = q (Fin.last r) := by
    have hp : frobenius G delta r ≫ Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) =
        Pi.π (fun _ : Fin (r+1) => G) 0 ≫ delta := by
      simp only [F4ProductCycleR35.frobenius, cycle, rotation, Category.assoc, forward_last,
        show (1 : Aut G).hom = 𝟙 G from rfl, Category.comp_id, productMap_projection]
    have hh := congrArg (fun w => w ≫ (Pi.π (fun _ : Fin (r+1) => G) (Fin.last r)).hom.hom) hx
    have hh' := congrArg (fun w : product G (r+1) ⟶ G => w.hom.hom) hp
    simp only [Grp.comp_hom_hom] at hh'
    rw [Category.assoc, hh'] at hh
    exact (Category.assoc _ _ _).trans hh
  have hcast (l : Fin r) : pointEnd k delta (q l.succ) = q l.castSucc := by
    have hp : frobenius G delta r ≫ Pi.π (fun _ : Fin (r+1) => G) l.castSucc =
        Pi.π (fun _ : Fin (r+1) => G) l.succ ≫ delta := by
      simp only [F4ProductCycleR35.frobenius, cycle, rotation, Category.assoc, forward_cast,
        productMap_projection]
    have hh := congrArg (fun w => w ≫ (Pi.π (fun _ : Fin (r+1) => G) l.castSucc).hom.hom) hx
    have hh' := congrArg (fun w : product G (r+1) ⟶ G => w.hom.hom) hp
    simp only [Grp.comp_hom_hom] at hh'
    rw [Category.assoc, hh'] at hh
    exact (Category.assoc _ _ _).trans hh
  let y : SkewFixedPoints.fixedSubgroup
      (SkewFixedPoints.skewF r (1 : MulAut (base k ⟶ G.X)) (pointEnd k delta)) :=
    ⟨fun l => q l.rev, by
      change SkewFixedPoints.skewF r (1 : MulAut (base k ⟶ G.X))
        (pointEnd k delta) (fun l => q l.rev) = (fun l => q l.rev)
      funext l
      cases l using Fin.cases with
      | zero =>
        change pointEnd k delta (q (Fin.last r).rev) = q (0 : Fin (r+1)).rev
        simpa only [Fin.rev_last, Fin.rev_zero] using hlast
      | succ l =>
        change pointEnd k delta (q l.castSucc.rev) = q l.succ.rev
        simpa only [Fin.rev_castSucc, Fin.rev_succ] using hcast l.rev⟩
  have h := SkewFixedPoints.fixed_coordinates r (1 : MulAut (base k ⟶ G.X))
    (pointEnd k delta) y j.rev
  change q j.rev.rev = (pointEnd k delta)^[j.rev.val] (q (0 : Fin (r+1)).rev) at h
  simp only [Fin.rev_rev, Fin.rev_zero] at h
  rw [← hlast, point_iteration k delta] at h
  change q j = q 0 ≫ (delta^(r+1-j.val)).hom.hom
  rw [h]
  have he : r+1-j.val = j.rev.val+1 := by
    have hj := Fin.add_rev_cast j
    omega
  rw [he, pow_succ, End.mul_def, Grp.comp_hom_hom]
  exact Category.assoc _ _ _

theorem first_fixed (x : base k ⟶ (product G (r+1)).X)
    (hx : x ≫ (frobenius G delta r).hom.hom = x) :
    pointProjection k (Fin (r+1)) (fun _ => G) 0 x ≫ (delta^(r+1)).hom.hom =
      pointProjection k (Fin (r+1)) (fun _ => G) 0 x := by
  simpa only [Fin.val_zero, Nat.sub_zero] using
    (fixed_coordinates k delta r x hx 0).symm

variable {N : Type} [Group N] (phi : MulAut N) (e : N →* (base k ⟶ G.X))
  (he : ∀ n, e (phi n) = e n ≫ delta.hom.hom) (hphi : phi^(r+1) = 1)
  (hinj : Function.Injective e)
  (hexact : ∀ x : base k ⟶ G.X, x ≫ (delta^(r+1)).hom.hom = x → ∃ n, e n = x)

include he hphi hinj in
theorem tuple_injective : Function.Injective (tuple k delta r e) := by
  intro a b h
  apply hinj
  have hp := congrArg (pointProjection k (Fin (r+1)) (fun _ => G) 0) h
  simpa only [tuple_first k delta r phi e he hphi] using hp

include he hphi hexact in
theorem fixed_surjective (x : fixedPoints k (frobenius G delta r)) :
    ∃ n, tuple k delta r e n = x.val := by
  have hx : x.val ≫ (frobenius G delta r).hom.hom = x.val := x.property
  obtain ⟨n, hn⟩ := hexact _ (first_fixed k delta r x.val hx)
  refine ⟨n, ?_⟩
  apply underlying_hom_ext k (Fin (r+1)) (fun _ => G)
  intro j
  change pointProjection k (Fin (r+1)) (fun _ => G) j (tuple k delta r e n) =
    pointProjection k (Fin (r+1)) (fun _ => G) j x.val
  rw [tuple_projection k delta r phi e he, embedding_power k delta phi e he,
    fixed_coordinates k delta r x.val hx, hn]

def fixedTuple : N →* fixedPoints k (frobenius G delta r) :=
  (tuple k delta r e).codRestrict _ (fun n => tuple_fixed k delta r phi e he hphi n)

def fixedEquiv : N ≃* fixedPoints k (frobenius G delta r) :=
  MulEquiv.ofBijective (fixedTuple k delta r phi e he hphi)
    ⟨fun a b h => tuple_injective k delta r phi e he hphi hinj (congrArg Subtype.val h),
      fun x => by
        obtain ⟨n, hn⟩ := fixed_surjective k delta r phi e he hphi hexact x
        exact ⟨n, Subtype.ext hn⟩⟩

theorem fixedEquiv_first (n : N) :
    pointProjection k (Fin (r+1)) (fun _ => G) 0
      (fixedEquiv k delta r phi e he hphi hinj hexact n).val = e n :=
  tuple_first k delta r phi e he hphi n

end Feit.F4ProductFixedPointsR35
