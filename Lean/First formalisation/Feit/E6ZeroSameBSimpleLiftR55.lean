import Feit.E6ZeroSameLiftPeriodsR55
import Feit.E6CyclicSeparationR38

/-! Lift the SAME adjoint B-Lang witness through the original central map.
Existing cubic-kernel/2-primary separation supplies injectivity on B. The
preimage of the already chosen b satisfies its Lang equation upstairs; no
second Lang witness is chosen. The same conjugated generator therefore lies
in the literal image of the split and twisted fixed-point subgroups.
Identifying those point groups with the original finite E6 model, and the
normal trace/full actor, remains an explicit original application boundary. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSameBSimpleLiftR55

variable {G Z N Q : Type*} [Group G] [Group Z] [Group N] [Group Q]

/-- The split fixed points, with literal Frobenius rather than an image oracle. -/
def splitFixed (F : G →* G) (f : ℕ) : Subgroup G :=
  let Ff : Monoid.End G := (Monoid.End.instMonoid G).npow f F
  (Ff : G →* G).eqLocus (MonoidHom.id G)

/-- The twisted fixed points retain the actual graph-composed Frobenius. -/
def twistedFixed (F tau : G →* G) (f : ℕ) : Subgroup G :=
  let Ff : Monoid.End G := (Monoid.End.instMonoid G).npow f F
  (tau.comp (Ff : G →* G)).eqLocus (MonoidHom.id G)

/-- Lift the already chosen below b, and transfer its same inverse-power equation. -/
theorem lift_same_lang (F : G →* G) (Fbar : Z →* Z) (pi : G →* Z)
    (hpiF : ∀ x, pi (F x) = Fbar (pi x)) (B T : Subgroup G)
    (hFB : ∀ x ∈ B, F x ∈ B)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hcube : ∀ x, pi x = 1 → x ^ 3 = 1)
    (hinter : ∀ x, x ∈ B → x ∈ T → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (a0 : G) (ha0 : a0 ∈ B) (k f : ℕ)
    (bbar : Z) (hbbar : bbar ∈ B.map pi)
    (hLang : bbar⁻¹ * Fbar^[f] bbar = (pi (a0 ^ k))⁻¹) :
    ∃ b ∈ B, pi b = bbar ∧ b⁻¹ * F^[f] b = (a0 ^ k)⁻¹ := by
  obtain ⟨b,hb,hpb⟩ := Subgroup.mem_map.mp hbbar
  have hinj := E6CyclicSeparationR38.original_injective pi B T hker hcube hinter
  have hiter (x : G) : pi (F^[f] x) = Fbar^[f] (pi x) :=
    (show Function.Semiconj pi F Fbar from hpiF).iterate_right f x
  have hFfb : F^[f] b ∈ B :=
    (show Set.MapsTo F (B : Set G) (B : Set G) from hFB).iterate f hb
  have hleft : b⁻¹ * F^[f] b ∈ B := B.mul_mem (B.inv_mem hb) hFfb
  have hright : (a0 ^ k)⁻¹ ∈ B := B.inv_mem (B.pow_mem ha0 k)
  have he : (⟨b⁻¹ * F^[f] b,hleft⟩ : B) = ⟨(a0 ^ k)⁻¹,hright⟩ := by
    apply hinj
    change pi (b⁻¹ * F^[f] b) = pi ((a0 ^ k)⁻¹)
    rw [map_mul, map_inv, hiter, hpb, map_inv]
    exact hLang
  exact ⟨b,hb,hpb,congrArg Subtype.val he⟩

/-- The SAME conjugated generator has a literal fixed lift in the original group. -/
theorem same_b_fixed_lift (F tau : G →* G) (Fbar : Z →* Z) (pi : G →* Z)
    (hpiF : ∀ x, pi (F x) = Fbar (pi x)) (B T : Subgroup G)
    (hFB : ∀ x ∈ B, F x ∈ B) (htB : ∀ x ∈ B, tau x = x)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hcube : ∀ x, pi x = 1 → x ^ 3 = 1)
    (hinter : ∀ x, x ∈ B → x ∈ T → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (a0 : G) (ha0 : a0 ∈ B) (haF : F a0 = a0) (k f : ℕ)
    (bbar : Z) (hbbar : bbar ∈ B.map pi)
    (hLang : bbar⁻¹ * Fbar^[f] bbar = (pi (a0 ^ k))⁻¹)
    (abar : Z) (ha : abar = bbar * pi a0 * bbar⁻¹) :
    ∃ b ∈ B, pi b = bbar ∧ b⁻¹ * F^[f] b = (a0 ^ k)⁻¹ ∧
      F^[f] (b * a0 * b⁻¹) = b * a0 * b⁻¹ ∧
      tau (b * a0 * b⁻¹) = b * a0 * b⁻¹ ∧
      pi (b * a0 * b⁻¹) = abar := by
  obtain ⟨b,hb,hpb,hL⟩ :=
    lift_same_lang F Fbar pi hpiF B T hFB hker hcube hinter a0 ha0 k f bbar hbbar hLang
  refine ⟨b,hb,hpb,hL,?_,?_,?_⟩
  · exact LangNormCarrier.conjugate_fixed F f b (a0 ^ k) hL a0 haF
      ((Commute.refl a0).pow_left k)
  · simp only [map_mul, map_inv, htB b hb, htB a0 ha0]
  · rw [map_mul, map_mul, map_inv, hpb]
    exact ha.symm

/-- Actual fixed lifts put the same below generator in both literal fixed images. -/
theorem same_generator_images (F tau : G →* G) (Fbar : Z →* Z) (pi : G →* Z)
    (hpiF : ∀ x, pi (F x) = Fbar (pi x)) (B T : Subgroup G)
    (hFB : ∀ x ∈ B, F x ∈ B) (htB : ∀ x ∈ B, tau x = x)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hcube : ∀ x, pi x = 1 → x ^ 3 = 1)
    (hinter : ∀ x, x ∈ B → x ∈ T → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (a0 : G) (ha0 : a0 ∈ B) (haF : F a0 = a0) (k f : ℕ)
    (bbar : Z) (hbbar : bbar ∈ B.map pi)
    (hLang : bbar⁻¹ * Fbar^[f] bbar = (pi (a0 ^ k))⁻¹)
    (abar : Z) (ha : abar = bbar * pi a0 * bbar⁻¹) :
    abar ∈ (splitFixed F f).map pi ∧ abar ∈ (twistedFixed F tau f).map pi := by
  obtain ⟨b,_hb,_hpb,_hL,hF,ht,hpa⟩ :=
    same_b_fixed_lift F tau Fbar pi hpiF B T hFB htB hker hcube hinter
      a0 ha0 haF k f bbar hbbar hLang abar ha
  constructor
  · exact Subgroup.mem_map.mpr ⟨b * a0 * b⁻¹,hF,hpa⟩
  · refine Subgroup.mem_map.mpr ⟨b * a0 * b⁻¹,?_,hpa⟩
    change tau (F^[f] (b * a0 * b⁻¹)) = b * a0 * b⁻¹
    rw [hF]
    exact ht

/-- SAME ambient L lies in the pullback of the actual simple fixed-point image.
The subgroup is defined by that image, not provided via a membership hypothesis. -/
theorem same_ambient_simple_membership
    (F tau : G →* G) (Fbar : Z →* Z) (pi : G →* Z)
    (hpiF : ∀ x, pi (F x) = Fbar (pi x)) (B T : Subgroup G)
    (hFB : ∀ x ∈ B, F x ∈ B) (htB : ∀ x ∈ B, tau x = x)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hcube : ∀ x, pi x = 1 → x ^ 3 = 1)
    (hinter : ∀ x, x ∈ B → x ∈ T → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (a0 : G) (ha0 : a0 ∈ B) (haF : F a0 = a0) (k f : ℕ)
    (bbar : Z) (hbbar : bbar ∈ B.map pi)
    (hLang : bbar⁻¹ * Fbar^[f] bbar = (pi (a0 ^ k))⁻¹)
    (i : N →* Z) (a : N) (ha : i a = bbar * pi a0 * bbar⁻¹)
    (action : Q →* MulAut N) :
    E6ZeroAmbientCyclicLineR55.lower action a ≤
      (((splitFixed F f).map pi).comap i).map SemidirectProduct.inl ∧
    E6ZeroAmbientCyclicLineR55.lower action a ≤
      (((twistedFixed F tau f).map pi).comap i).map SemidirectProduct.inl := by
  obtain ⟨hs,ht⟩ := same_generator_images F tau Fbar pi hpiF B T hFB htB
    hker hcube hinter a0 ha0 haF k f bbar hbbar hLang (i a) ha
  constructor
  · exact Subgroup.map_mono (Subgroup.zpowers_le.mpr hs)
  · exact Subgroup.map_mono (Subgroup.zpowers_le.mpr ht)

end Feit.E6ZeroSameBSimpleLiftR55
