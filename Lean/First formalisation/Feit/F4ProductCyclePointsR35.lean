import Feit.F4ProductCycleR35
import Feit.GroupSchemeNormTransportR12
import Feit.GroupSchemeProductNormalizerR8

/-! The actual finite-point tuple homomorphism for the original F4 product.
Only its parameter is a finite-group automorphism; delta remains a forward
group-scheme endomorphism. The same construction applies to S and the torus. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.F4ProductCyclePointsR35
open AlgebraicSchemeActionR8 GroupSchemeProductNormalizerR8
open CyclicEndomorphismFixedR8 (product)
open F4ProductCycleR35 CategoricalSkewRotationR8 SkewEndomorphismNaturalityR8
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {G : Grp (Over (Spec (CommRingCat.of k)))} (delta : End G) (r : ℕ)
  {N : Type} [Group N] (phi : MulAut N) (e : N →* (base k ⟶ G.X))
  (he : ∀ n, e (phi n) = e n ≫ delta.hom.hom)

include he in
theorem embedding_power (m : ℕ) (n : N) :
    e ((phi^m) n) = e n ≫ (delta^m).hom.hom := by
  induction m with
  | zero =>
    change e n = e n ≫ 𝟙 _
    exact (Category.comp_id _).symm
  | succ m ih =>
    simp only [pow_succ', MulAut.mul_apply, he, ih, End.mul_def, Grp.comp_hom_hom, Category.assoc]

/-- A genuine group homomorphism, obtained from the literal descending
group-scheme morphism, rather than an arbitrary coordinate function. -/
def tuple : N →* (base k ⟶ (product G (r+1)).X) :=
  (GroupSchemeNormTransportR12.pointMap k (descending G delta r)).comp e

include he in
theorem tuple_projection (n : N) (i : Fin (r+1)) :
    pointProjection k (Fin (r+1)) (fun _ => G) i (tuple k delta r e n) =
      e ((phi^(r+1-i.val)) n) := by
  have hp := congrArg (fun q : G ⟶ G => q.hom.hom) (descending_projection G delta r i)
  change (e n ≫ (descending G delta r).hom.hom) ≫ (Pi.π (fun _ : Fin (r+1) => G) i).hom.hom = _
  simp only [Grp.comp_hom_hom] at hp
  rw [Category.assoc, hp]
  exact (embedding_power k delta phi e he _ n).symm

variable (hphi : phi^(r+1) = 1)
include he hphi

theorem tuple_first (n : N) :
    pointProjection k (Fin (r+1)) (fun _ => G) 0 (tuple k delta r e n) = e n := by
  rw [tuple_projection k delta r phi e he, Fin.val_zero, Nat.sub_zero,
    hphi, MulAut.one_apply]

theorem tuple_fixed (n : N) :
    tuple k delta r e n ≫ (frobenius G delta r).hom.hom = tuple k delta r e n := by
  apply underlying_hom_ext k (Fin (r+1)) (fun _ => G)
  intro i
  cases i using Fin.lastCases with
  | last =>
    have h : frobenius G delta r ≫ Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) =
        Pi.π (fun _ : Fin (r+1) => G) 0 ≫ delta := by
      simp only [F4ProductCycleR35.frobenius, cycle, rotation, Category.assoc, forward_last,
        show (1 : Aut G).hom = 𝟙 G from rfl, Category.comp_id, productMap_projection]
    have hp := congrArg (fun q : product G (r+1) ⟶ G => q.hom.hom) h
    simp only [Grp.comp_hom_hom] at hp
    rw [Category.assoc, hp, ← Category.assoc]
    change pointProjection k (Fin (r+1)) (fun _ => G) 0 (tuple k delta r e n) ≫
      delta.hom.hom = pointProjection k (Fin (r+1)) (fun _ => G) (Fin.last r) _
    rw [tuple_first k delta r phi e he hphi, tuple_projection k delta r phi e he,
      Fin.val_last, show r+1-r=1 by omega, pow_one, he]
  | cast j =>
    have h : frobenius G delta r ≫ Pi.π (fun _ : Fin (r+1) => G) j.castSucc =
        Pi.π (fun _ : Fin (r+1) => G) j.succ ≫ delta := by
      simp only [F4ProductCycleR35.frobenius, cycle, rotation, Category.assoc, forward_cast,
        productMap_projection]
    have hp := congrArg (fun q : product G (r+1) ⟶ G => q.hom.hom) h
    simp only [Grp.comp_hom_hom] at hp
    rw [Category.assoc, hp, ← Category.assoc]
    change pointProjection k (Fin (r+1)) (fun _ => G) j.succ (tuple k delta r e n) ≫
      delta.hom.hom = pointProjection k (Fin (r+1)) (fun _ => G) j.castSucc _
    rw [tuple_projection k delta r phi e he, tuple_projection k delta r phi e he,
      Fin.val_succ, Fin.val_castSucc, ← he, ← MulAut.mul_apply, ← pow_succ']
    rw [show r+1-(j.val+1)+1 = r+1-j.val by omega]

/-- The scheme's backward coordinate permutation acts as positive phi on
the same finite parameter, with no point-only replacement of the scheme map. -/
theorem tuple_backward (n : N) :
    tuple k delta r e (phi n) =
      tuple k delta r e n ≫ (cycle G r).inv.hom.hom := by
  apply underlying_hom_ext k (Fin (r+1)) (fun _ => G)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : (cycle G r).inv ≫ Pi.π (fun _ : Fin (r+1) => G) 0 =
        Pi.π (fun _ : Fin (r+1) => G) (Fin.last r) := by
      simp only [cycle, rotation, backward_zero, show (1 : Aut G).inv = 𝟙 G from rfl, Category.comp_id]
    have hp := congrArg (fun q : product G (r+1) ⟶ G => q.hom.hom) h
    simp only [Grp.comp_hom_hom] at hp
    rw [Category.assoc, hp]
    change pointProjection k (Fin (r+1)) (fun _ => G) 0 (tuple k delta r e (phi n)) =
      pointProjection k (Fin (r+1)) (fun _ => G) (Fin.last r) (tuple k delta r e n)
    rw [tuple_first k delta r phi e he hphi, tuple_projection k delta r phi e he,
      Fin.val_last, show r+1-r=1 by omega, pow_one]
  · have h : (cycle G r).inv ≫ Pi.π (fun _ : Fin (r+1) => G) j.succ =
        Pi.π (fun _ : Fin (r+1) => G) j.castSucc := by
      simp only [cycle, rotation, backward_succ]
    have hp := congrArg (fun q : product G (r+1) ⟶ G => q.hom.hom) h
    simp only [Grp.comp_hom_hom] at hp
    rw [Category.assoc, hp]
    change pointProjection k (Fin (r+1)) (fun _ => G) j.succ (tuple k delta r e (phi n)) =
      pointProjection k (Fin (r+1)) (fun _ => G) j.castSucc (tuple k delta r e n)
    rw [tuple_projection k delta r phi e he, tuple_projection k delta r phi e he,
      Fin.val_succ, Fin.val_castSucc, ← MulAut.mul_apply, ← pow_succ]
    rw [show r+1-(j.val+1)+1 = r+1-j.val by omega]

theorem tuple_backward_power (m : ℕ) (n : N) :
    tuple k delta r e ((phi^m) n) =
      tuple k delta r e n ≫ ((cycle G r)⁻¹ ^ m).hom.hom.hom := by
  induction m with
  | zero =>
    change tuple k delta r e n = tuple k delta r e n ≫ 𝟙 _
    exact (Category.comp_id _).symm
  | succ m ih =>
    simp only [pow_succ', MulAut.mul_apply, tuple_backward k delta r phi e he hphi, ih]
    exact Category.assoc _ _ _

/-- The entire finite cyclic scheme action has the prescribed positive
action on the same fixed tuple, not merely its distinguished generator. -/
theorem tuple_cyclic (z : Multiplicative (ZMod (r+1))) (n : N) :
    tuple k delta r e (FixedFrobeniusRestrictionR6.cyclicHom (r+1) phi hphi z n) =
      tuple k delta r e n ≫ (rotationAction G r z).hom.hom.hom := by
  have hz : z = Multiplicative.ofAdd ((z.toAdd.val : ℕ) : ZMod (r+1)) :=
    (congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val z.toAdd)).symm
  rw [hz, FixedFrobeniusRestrictionR6.cyclicHom_nat, rotationAction_nat]
  exact tuple_backward_power k delta r phi e he hphi _ n

end Feit.F4ProductCyclePointsR35
