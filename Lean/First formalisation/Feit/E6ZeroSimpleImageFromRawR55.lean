import Feit.E6ZeroSameBSimpleLiftR55

/-! Attach the SAME raw downstairs generator to the fixed-image lift.
Only a preimage of that generator in the actual B is selected. Its Frobenius
fixedness follows from the retained injectivity on B, not from a new fixed-lift
input. The already selected b, phase exponent k and conjugated a are unchanged.
The application uses k = kappa * (m * s.val), with the same upper-selected s.
Identifying the fixed-image pullback with the actual simple group, and its
normal character/cover/full actor, remains an original geometric boundary. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSimpleImageFromRawR55

variable {G Z N Q : Type*} [Group G] [Group Z] [Group N] [Group Q]

/-- The raw downstairs generator supplies its own fixed lift; the SAME ambient
cyclic subgroup then lies in both literal fixed-point-image pullbacks. -/
theorem from_same_raw_generator
    (F tau : G →* G) (Fbar : Z →* Z) (pi : G →* Z)
    (hpiF : ∀ x, pi (F x) = Fbar (pi x)) (B T : Subgroup G)
    (hFB : ∀ x ∈ B, F x ∈ B) (htB : ∀ x ∈ B, tau x = x)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hcube : ∀ x, pi x = 1 → x ^ 3 = 1)
    (hinter : ∀ x, x ∈ B → x ∈ T → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (i : N →* Z) (a0 : N) (ha0 : i a0 ∈ B.map pi)
    (haF : Fbar (i a0) = i a0) (k f : ℕ)
    (bbar : Z) (hbbar : bbar ∈ B.map pi)
    (hLang : bbar⁻¹ * Fbar^[f] bbar = (i (a0 ^ k))⁻¹)
    (a : N) (ha : i a = bbar * i a0 * bbar⁻¹)
    (action : Q →* MulAut N) :
    E6ZeroAmbientCyclicLineR55.lower action a ≤
      (((E6ZeroSameBSimpleLiftR55.splitFixed F f).map pi).comap i).map
        SemidirectProduct.inl ∧
    E6ZeroAmbientCyclicLineR55.lower action a ≤
      (((E6ZeroSameBSimpleLiftR55.twistedFixed F tau f).map pi).comap i).map
        SemidirectProduct.inl := by
  obtain ⟨aG,haG,hpaG⟩ := Subgroup.mem_map.mp ha0
  have hinj := E6CyclicSeparationR38.original_injective pi B T hker hcube hinter
  have hFaG : F aG = aG := by
    have he : (⟨F aG,hFB aG haG⟩ : B) = ⟨aG,haG⟩ := by
      apply hinj
      change pi (F aG) = pi aG
      rw [hpiF, hpaG, haF]
    exact congrArg Subtype.val he
  have hL : bbar⁻¹ * Fbar^[f] bbar = (pi (aG ^ k))⁻¹ := by
    simpa only [map_pow, hpaG] using hLang
  have hA : i a = bbar * pi aG * bbar⁻¹ := by
    simpa only [hpaG] using ha
  exact E6ZeroSameBSimpleLiftR55.same_ambient_simple_membership
    F tau Fbar pi hpiF B T hFB htB hker hcube hinter aG haG hFaG k f
    bbar hbbar hL i a hA action

end Feit.E6ZeroSimpleImageFromRawR55
