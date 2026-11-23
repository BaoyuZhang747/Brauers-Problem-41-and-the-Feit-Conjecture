import Feit.E6O7GammaFixedLangRootR44
import Feit.E6CyclicSeparationR38
import Feit.GroupSchemePointEndPowerR11
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The original characteristic-two E6 witnesses use one graph-fixed Lang point.
The Atlas order-eight input is on the standard Sp6(2) carrier, identified with
B0^phiPrime by the actual point-level B3/C3 equivalence. The order-three point
is derived from the actual fixed torus cardinality. Both are conjugated by the
same Lang point, passed through the original central map, and lifted to the
same simple image. No target S-valued order or cyclic-line outcome is assumed.

Source152 input112[3,4] binds the original models and published inputs:
MT18.14(a), p.164 (point bijection, not scheme isomorphism); Atlas pp.46-47;
DM1.8/1.15 and the standard representative for the actual graph-fixed Lang call.
The later B-Lang point used by the character argument is a different witness.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6CharacteristicTwoSameLangWitnessesR66
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemePointEndPowerR11

/-- The precise original finite and geometric inputs produce both simple-group
witnesses, with literal same-Lang image identities and the whole graph-fixed B. -/
theorem original_witnesses
    (k : Type) [Field k]
    (G M : Grp (Over (Spec (CommRingCat.of k)))) (iM : M ⟶ G)
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (phi : End G) (FM : End M)
    (hDomain : FiniteModelSteinbergR11.Domain K k M FM)
    (hFM : iM ≫ phi = FM ≫ iM)
    (gamma : Aut G) (hgamma : iM ≫ gamma.hom = iM)
    (w : base k ⟶ M.X)
    (B0 Tminus Tplus : Subgroup (base k ⟶ G.X))
    (hcentral : ∀ x ∈ B0, ∀ y ∈ Tminus, Commute x y)
    (hgammaB0 : ∀ x ∈ B0, pointAut k gamma x = x)
    (hgammaTminus : ∀ x ∈ Tminus, pointAut k gamma x = x)
    (hinter : ∀ x, x ∈ B0 ⊔ Tminus → x ∈ Tplus → x = 1)
    (AtlasSp6 : Type*) [Group AtlasSp6]
    (hAtlas : ∃ a : AtlasSp6, orderOf a = 8)
    (S Z : Type*) [Group S] [Group Z]
    (pi : (base k ⟶ G.X) →* Z) (Fbar tau : Z →* Z)
    (hpiF : ∀ x, pi (pointEnd k phi x) = Fbar (pi x))
    (hpiGamma : ∀ x, pi (pointAut k gamma x) = tau (pi x))
    (hker : ∀ x, pi x = 1 → x ∈ Tplus)
    (hcube : ∀ x, pi x = 1 → x ^ 3 = 1)
    (i : S →* Z) (hi : Function.Injective i) (f : ℕ)
    (hfixed : ∀ x, Fbar^[f] x = x → tau x = x → ∃ s, i s = x) :
    let psi := innerEnd k G (E6O7GammaFixedLangRootR44.points k G M iM w) * phi
    let C := B0 ⊓ (pointEnd k psi).eqLocus (MonoidHom.id _)
    let H := Tminus ⊓ (pointEnd k psi).eqLocus (MonoidHom.id _)
    ∀ (eAtlas : C ≃* AtlasSp6) (hTcard : Nat.card H = 3),
      ∃ (g : base k ⟶ G.X) (u0 : C) (t0 : H) (u t : S),
        g⁻¹ * pointEnd k phi g = E6O7GammaFixedLangRootR44.points k G M iM w ∧
        pointAut k gamma g = g ∧
        orderOf u0 = 8 ∧ orderOf t0 = 3 ∧
        i u = pi (g * (u0 : base k ⟶ G.X) * g⁻¹) ∧
        i t = pi (g * (t0 : base k ⟶ G.X) * g⁻¹) ∧
        orderOf u = 8 ∧ orderOf t = 3 ∧ Commute u t ∧
        i u ∈ (B0 ⊔ Tminus).map (pi.comp (MulAut.conj g).toMonoidHom) ∧
        i t ∈ (B0 ⊔ Tminus).map (pi.comp (MulAut.conj g).toMonoidHom) ∧
        Fbar (i u) = i u ∧ Fbar (i t) = i t ∧
        (∀ z ∈ (B0 ⊔ Tminus).map (pi.comp (MulAut.conj g).toMonoidHom),
          tau z = z) := by
  intro psi C H eAtlas hTcard
  obtain ⟨g, hg, hggamma⟩ :=
    E6O7GammaFixedLangRootR44.fixed_group_lang k G M iM phi FM hFM gamma hgamma
      (hLang K k M FM hDomain) w
  let c := MulAut.conj g
  let j := pi.comp c.toMonoidHom
  let Bpre := B0 ⊔ Tminus
  have htransport (x : base k ⟶ G.X) :
      pointEnd k phi (c x) = c (pointEnd k psi x) := by
    have hs : phi * innerEnd k G g = innerEnd k G g * psi :=
      GroupSchemeLangConjugateR12.lang_intertwines k G phi
        (E6O7GammaFixedLangRootR44.points k G M iM w) g hg
    have hp := congrArg (pointEndHom k) hs
    rw [map_mul, map_mul] at hp
    have hx := congrArg (fun q : Monoid.End (base k ⟶ G.X) => q x) hp
    change pointEnd k phi (pointEnd k (innerEnd k G g) x) =
      pointEnd k (innerEnd k G g) (pointEnd k psi x) at hx
    change pointEnd k phi (g * x * g⁻¹) = g * pointEnd k psi x * g⁻¹
    simpa only [innerEnd_point] using hx
  have hgraphPre (x : base k ⟶ G.X) (hx : x ∈ Bpre) : pointAut k gamma x = x := by
    have hle : Bpre ≤ (pointAut k gamma).toMonoidHom.eqLocus (MonoidHom.id _) :=
      sup_le (fun y hy => hgammaB0 y hy) (fun y hy => hgammaTminus y hy)
    exact hle hx
  have hgraph (x : base k ⟶ G.X) (hx : x ∈ Bpre) : tau (j x) = j x := by
    change tau (pi (c x)) = pi (c x)
    rw [← hpiGamma]
    change pi (pointAut k gamma (g * x * g⁻¹)) = pi (g * x * g⁻¹)
    simp only [map_mul, map_inv, hggamma, hgraphPre x hx]
  have hkerj (x : base k ⟶ G.X) (hx : j x = 1) : pi x = 1 := by
    have he : (MulAut.conj (pi g)) (pi x) = 1 := by
      change pi g * pi x * (pi g)⁻¹ = 1
      change pi (g * x * g⁻¹) = 1 at hx
      simpa only [map_mul, map_inv] using hx
    apply (MulAut.conj (pi g)).injective
    simpa only [map_one] using he
  have hinj : Function.Injective (j.comp Bpre.subtype) :=
    E6CyclicSeparationR38.original_injective j Bpre Tplus
      (fun x hx => hker x (hkerj x hx))
      (fun x hx => hcube x (hkerj x hx))
      (fun x hxB hxT => ⟨0, by simp only [hinter x hxB hxT, one_pow]⟩)
  obtain ⟨a8, ha8⟩ := hAtlas
  let u0 : C := eAtlas.symm a8
  have hu0 : orderOf u0 = 8 := (eAtlas.symm.orderOf_eq a8).trans ha8
  letI : Finite H := Nat.finite_of_card_ne_zero (by simpa only [hTcard] using (by decide : 3 ≠ 0))
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨t0, ht0⟩ := exists_prime_orderOf_dvd_card' (G := H) 3
    (by simpa only [hTcard] using (dvd_refl 3))
  have huB : (u0 : base k ⟶ G.X) ∈ Bpre :=
    (show B0 ≤ Bpre from le_sup_left) u0.property.1
  have htB : (t0 : base k ⟶ G.X) ∈ Bpre :=
    (show Tminus ≤ Bpre from le_sup_right) t0.property.1
  have hFj (x : base k ⟶ G.X) (hx : pointEnd k psi x = x) : Fbar (j x) = j x := by
    change Fbar (pi (c x)) = pi (c x)
    rw [← hpiF, htransport, hx]
  have huF : Fbar (j (u0 : base k ⟶ G.X)) = j (u0 : base k ⟶ G.X) := hFj u0 u0.property.2
  have htF : Fbar (j (t0 : base k ⟶ G.X)) = j (t0 : base k ⟶ G.X) := hFj t0 t0.property.2
  obtain ⟨u, hu⟩ := hfixed (j (u0 : base k ⟶ G.X))
    (Function.iterate_fixed huF f) (hgraph u0 huB)
  obtain ⟨t, ht⟩ := hfixed (j (t0 : base k ⟶ G.X))
    (Function.iterate_fixed htF f) (hgraph t0 htB)
  have horder (x : base k ⟶ G.X) (hx : x ∈ Bpre) : orderOf (j x) = orderOf x := by
    let xb : Bpre := ⟨x, hx⟩
    exact (orderOf_injective (j.comp Bpre.subtype) hinj xb).trans
      (orderOf_injective Bpre.subtype Subtype.val_injective xb).symm
  have huOrder : orderOf u = 8 := by
    calc
      orderOf u = orderOf (i u) := (orderOf_injective i hi u).symm
      _ = orderOf (j (u0 : base k ⟶ G.X)) := congrArg orderOf hu
      _ = orderOf (u0 : base k ⟶ G.X) := horder u0 huB
      _ = orderOf u0 := orderOf_injective C.subtype Subtype.val_injective u0
      _ = 8 := hu0
  have htOrder : orderOf t = 3 := by
    calc
      orderOf t = orderOf (i t) := (orderOf_injective i hi t).symm
      _ = orderOf (j (t0 : base k ⟶ G.X)) := congrArg orderOf ht
      _ = orderOf (t0 : base k ⟶ G.X) := horder t0 htB
      _ = orderOf t0 := orderOf_injective H.subtype Subtype.val_injective t0
      _ = 3 := ht0
  have hcomm : Commute u t := by
    apply hi
    change i (u * t) = i (t * u)
    simpa only [map_mul, hu, ht] using
      ((hcentral u0 u0.property.1 t0 t0.property.1).map j).eq
  refine ⟨g, u0, t0, u, t, hg, hggamma, hu0, ht0, hu, ht, huOrder, htOrder, hcomm,
    Subgroup.mem_map.mpr ⟨u0, huB, hu.symm⟩,
    Subgroup.mem_map.mpr ⟨t0, htB, ht.symm⟩, ?_, ?_, ?_⟩
  · simpa only [hu] using huF
  · simpa only [ht] using htF
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz
    exact hgraph x hx

end Feit.E6CharacteristicTwoSameLangWitnessesR66
