import Feit.E6CharacteristicTwoSameLangWitnessesR66

/-! The original characteristic-two geometry uses the SAME initial Lang g.
The actual connected pre-subgroup BG, its point image, and the positive finite
model for psi^f derive Lang surjectivity on the literal conjugated image B_g.
The later b in B_g is not the initial g. Source152 input112[6] supplies the
precise original positive model attachment; no target B-Lang or simple-group
order hypothesis is assumed. The accepted order-eight/order-three constructor
is called once, without replaying its Atlas, Cauchy, or central-kernel proofs. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6CharacteristicTwoSameLangGeometryR66
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemePointEndPowerR11

theorem original_geometry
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
    (hfixed : ∀ x, Fbar^[f] x = x → tau x = x → ∃ s, i s = x)
    (BG : Grp (Over (Spec (CommRingCat.of k)))) (iBG : BG ⟶ G)
    (KB : Type) [Field KB] [Fintype KB] [Algebra KB k] (FB : End BG)
    (hBDomain : FiniteModelSteinbergR11.Domain KB k BG FB)
    (hBimage : (E6O7GammaFixedLangRootR44.points k G BG iBG).range = B0 ⊔ Tminus) :
    let psi := innerEnd k G (E6O7GammaFixedLangRootR44.points k G M iM w) * phi
    let C := B0 ⊓ (pointEnd k psi).eqLocus (MonoidHom.id _)
    let H := Tminus ⊓ (pointEnd k psi).eqLocus (MonoidHom.id _)
    ∀ (hBpower : iBG ≫ psi^f = FB ≫ iBG) (eAtlas : C ≃* AtlasSp6) (hTcard : Nat.card H = 3),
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
          tau z = z) ∧
        (∀ z ∈ (B0 ⊔ Tminus).map (pi.comp (MulAut.conj g).toMonoidHom),
          ∃ b ∈ (B0 ⊔ Tminus).map (pi.comp (MulAut.conj g).toMonoidHom),
            b⁻¹ * Fbar^[f] b = z) := by
  intro psi C H hBpower eAtlas hTcard
  obtain ⟨g, u0, t0, u, t, hg, hggamma, hu0, ht0, hu, ht, huOrder, htOrder,
      hcomm, huB, htB, hFu, hFt, hgraph⟩ :=
    E6CharacteristicTwoSameLangWitnessesR66.original_witnesses
      k G M iM K hLang phi FM hDomain hFM gamma hgamma w
      B0 Tminus Tplus hcentral hgammaB0 hgammaTminus hinter AtlasSp6 hAtlas
      S Z pi Fbar tau hpiF hpiGamma hker hcube i hi f hfixed eAtlas hTcard
  let c := MulAut.conj g
  let j := pi.comp c.toMonoidHom
  let pBG := E6O7GammaFixedLangRootR44.points k G BG iBG
  let J := j.comp pBG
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
  have hsemi : Function.Semiconj j (pointEnd k psi) Fbar := by
    intro x
    change pi (c (pointEnd k psi x)) = Fbar (pi (c x))
    rw [← hpiF, htransport]
  have hJ (x : base k ⟶ BG.X) :
      Fbar^[f] (J x) = J (pointEnd k FB x) := by
    change Fbar^[f] (j (pBG x)) = j (pBG (pointEnd k FB x))
    calc
      Fbar^[f] (j (pBG x)) = j ((pointEnd k psi)^[f] (pBG x)) :=
        (hsemi.iterate_right f (pBG x)).symm
      _ = j (pointEnd k (psi^f) (pBG x)) :=
        congrArg j (GroupSchemePointEndPowerR11.iterate_apply k psi f (pBG x))
      _ = j (pBG (pointEnd k FB x)) :=
        congrArg j (E6O7GammaFixedLangRootR44.points_frobenius k G BG iBG
          (psi^f) FB hBpower x)
  refine ⟨g, u0, t0, u, t, hg, hggamma, hu0, ht0, hu, ht, huOrder, htOrder,
    hcomm, huB, htB, hFu, hFt, hgraph, ?_⟩
  intro z hz
  obtain ⟨x, hx, hxz⟩ := Subgroup.mem_map.mp hz
  have hxrange : x ∈ pBG.range := by
    change x ∈ (E6O7GammaFixedLangRootR44.points k G BG iBG).range
    rw [hBimage]
    exact hx
  obtain ⟨y, hy⟩ := hxrange
  obtain ⟨v, hv⟩ := hLang KB k BG FB hBDomain y
  refine ⟨J v, ?_, ?_⟩
  · apply Subgroup.mem_map.mpr
    have hvimage : pBG v ∈ B0 ⊔ Tminus := by
      rw [← hBimage]
      exact ⟨v, rfl⟩
    exact ⟨pBG v, hvimage, rfl⟩
  · calc
      (J v)⁻¹ * Fbar^[f] (J v) = J (v⁻¹ * pointEnd k FB v) := by
        rw [hJ, map_mul, map_inv]
      _ = J y := congrArg J hv
      _ = j x := congrArg j hy
      _ = z := hxz

end Feit.E6CharacteristicTwoSameLangGeometryR66
