import Feit.RegularExtensionCharacterStabilizersR8
import Feit.EmbeddedNormalFiberCoordinatesR8

/-! The original regular-embedding quotient supplies the supplement. The
selected series supplies the ambient automorphism image. Their restrictions
give the actual chi/beta stabilizers and the literal original lower Levi.
Neither a matched pair nor the full chi-stabilizer image is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.ProperLeviRegularCarrierR41

private theorem regular_factor
    {S A J : Type} [Group S] [Group A] [Group J]
    (j : S →* A) (q : A →* J) (B0 : Subgroup A)
    (hker : q.ker = j.range)
    (hquot : ∀ g : A, ∃ b : B0, q b.val = q g) (g : A) :
    ∃ (n : S) (b : B0), j n * b.val = g := by
  obtain ⟨b, hb⟩ := hquot g
  have hn : g * b.val⁻¹ ∈ q.ker := by
    change q (g * b.val⁻¹) = 1
    rw [map_mul, map_inv, hb, mul_inv_cancel]
  rw [hker] at hn
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, b, ?_⟩
  rw [hn]
  exact inv_mul_cancel_right g b.val

private theorem action_kernel
    {S A : Type} [Group S] [Group A]
    (j : S →* A) (hj : Function.Injective j) (rho : A →* MulAut S)
    (hsquare : ∀ g n, j (rho g n) = g * j n * g⁻¹) :
    rho.ker = Subgroup.centralizer (j.range : Set A) := by
  ext g
  constructor
  · intro hg y hy
    obtain ⟨n, rfl⟩ := hy
    have hact : rho g = 1 := hg
    have he : rho g n = n := by rw [hact]; rfl
    have hc := hsquare g n
    rw [he] at hc
    exact (mul_inv_eq_iff_eq_mul.mp hc.symm).symm
  · intro hg
    apply MulEquiv.ext
    intro n
    apply hj
    change j (rho g n) = j n
    rw [hsquare, ← hg (j n) ⟨n, rfl⟩, mul_inv_cancel_right]

/-- The lower subgroup is the beta stabilizer inside the same regular
ambient. Its intersection is the original preimage Levi, and its upper
group induces precisely the full automorphism stabilizer of this chi. -/
theorem original_stabilizer_geometry
    {S A J I : Type} [Group S] [Group A] [Group J]
    (j : S →* A) (hj : Function.Injective j) (rho : A →* MulAut S)
    (hsquare : ∀ g n, j (rho g n) = g * j n * g⁻¹)
    (q : A →* J) (B0 : Subgroup A) (hker : q.ker = j.range)
    (hquot : ∀ g : A, ∃ b : B0, q b.val = q g)
    (chi : Irr S) (beta : Irr (B0.comap j))
    (rhoM : B0 →* MulAut (B0.comap j))
    (hwhole : ∀ b : B0, Irr.automorphism (rho b.val) chi = chi ↔
      Irr.automorphism (rhoM b) beta = beta)
    (label : Irr S → I)
    (hseries : ∀ v : MulAut S, v ∈ rho.range ↔
      label (Irr.automorphism v chi) = label chi)
    (hkernelB : rho.ker ≤ B0) :
    let U := RegularExtensionCharacterStabilizersR8.upper S A rho chi
    let B := RegularExtensionCharacterStabilizersR8.lower S A rho chi B0
    U = j.range ⊔ B ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer
        A (B0.comap j) B0 rhoM beta = B ∧
      B.comap j = B0.comap j ∧
      Subgroup.centralizer (j.range : Set A) ≤ B ∧
      U.map rho = SelectorStabilizerGeometryR2.automorphisms chi ∧
      ∃ eM : B0.comap j ≃* (j.range ⊓ B : Subgroup A),
        ∀ m : B0.comap j, (eM m).val = j m.val := by
  dsimp only
  let U := RegularExtensionCharacterStabilizersR8.upper S A rho chi
  let B := RegularExtensionCharacterStabilizersR8.lower S A rho chi B0
  have hinner : j.range ≤ U :=
    RegularExtensionCharacterStabilizersR8.inner_le S A j hj rho hsquare chi
  have hpre : B.comap j = B0.comap j := by
    ext n
    constructor
    · exact fun hn => hn.2
    · exact fun hn => ⟨hinner ⟨n, rfl⟩, hn⟩
  have hcentral : Subgroup.centralizer (j.range : Set A) ≤ B := by
    rw [← action_kernel j hj rho hsquare]
    exact le_inf (RegularExtensionCharacterStabilizersR8.kernel_le S A rho chi) hkernelB
  have himage : U.map rho = SelectorStabilizerGeometryR2.automorphisms chi := by
    ext v
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hv
      have hvfix : Irr.automorphism v chi = chi := hv
      obtain ⟨g, hg⟩ := (hseries v).mpr (congrArg label hvfix)
      refine ⟨g, ?_, hg⟩
      change Irr.automorphism (rho g) chi = chi
      rw [hg]
      exact hvfix
  letI : j.range.Normal := EmbeddedNormalFiberCoordinatesR8.range_normal j rho hsquare
  let eM : B0.comap j ≃* (j.range ⊓ B : Subgroup A) :=
    (MulEquiv.subgroupCongr hpre.symm).trans
      (EmbeddedNormalFiberCoordinatesR8.intersectionEquiv j hj B)
  refine ⟨RegularExtensionCharacterStabilizersR8.upper_eq_sup S A j hj rho hsquare
      chi B0 (regular_factor j q B0 hker hquot),
    RegularExtensionCharacterStabilizersR8.betaStabilizer_eq_lower S A rho
      (B0.comap j) chi B0 rhoM beta hwhole,
    hpre, hcentral, himage, eM, ?_⟩
  intro m
  rfl

end Feit.ProperLeviRegularCarrierR41
