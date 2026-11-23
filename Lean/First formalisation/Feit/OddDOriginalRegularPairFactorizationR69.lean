import Feit.OddDOriginalY0CanonicalBetaFieldR67
import Feit.OddDOriginalRegularAdjointProjectionR67
import Feit.OddDOriginalPinnedCoordinateMapsR67
import Feit.OddDOriginalPinnedRegularGeneratorsR67
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Feit.CenterQuotientAutomorphisms
import Feit.EmbeddedPairAutomorphismsR3
import Mathlib.Tactic.Group

/-! Original regular-times-pair factorization on the SAME finite Spin model.
This is NEW mathematics extracted from unaccepted WORK; the failed Y0 module
is not imported or treated as a cached provider. The literal simple-image
descent, actual regular projection and accepted pinned regular representatives
derive the factorization. StandardAdjointAutomorphismInput is the precise
uniform GLS law on the actual standard pinned model, not an arbitrary original
actor or pair outcome. The original model interpretation remains explicit.
This module does not prove the final character actor or replace G by N. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.OddDOriginalRegularPairFactorizationR69

/-! Source-only private helper fragment for the actual y0 pinned-generator
application. The final caller supplies the literal regular projection, not an
arbitrary actor-generation input. No declaration here is admitted or compiled. -/

private def originalSimpleProjection
    {G A : Type} [Group G] [Group A]
    (N : Subgroup G) (kappa : G →* A) : N →* N.map kappa where
  toFun n := ⟨kappa n.val, ⟨n.val, n.property, rfl⟩⟩
  map_one' := Subtype.ext (map_one kappa)
  map_mul' n m := Subtype.ext (map_mul kappa n.val m.val)

private theorem originalSimpleProjection_surjective
    {G A : Type} [Group G] [Group A]
    (N : Subgroup G) (kappa : G →* A) :
    Function.Surjective (originalSimpleProjection N kappa) := by
  rintro ⟨a, g, hg, hga⟩
  exact ⟨⟨g, hg⟩, Subtype.ext hga⟩

/-- This is the existing original centre-inclusion square, applied to the
literal regular projection. It adds no centre-comparison premise. -/
private theorem originalSimpleProjection_kernel
    {G H A : Type} [Group G] [Group H] [Group A]
    (N : Subgroup G) (kappa : G →* A)
    (aPoint : A →* H ⧸ Subgroup.center H) (haPoint : Function.Injective aPoint)
    (iN : N →* H) (hiN : Function.Injective iN)
    (iNZ : Subgroup.center N →* Subgroup.center H)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : H) = iN (z : N))
    (hProjection : ∀ n : N,
      aPoint (kappa n.val) = QuotientGroup.mk' (Subgroup.center H) (iN n)) :
    (originalSimpleProjection N kappa).ker = Subgroup.center N := by
  ext n
  constructor
  · intro hn
    have hn' : originalSimpleProjection N kappa n = 1 := hn
    have hnA : kappa n.val = 1 := congrArg Subtype.val hn'
    have hnH : iN n ∈ Subgroup.center H := by
      apply (QuotientGroup.eq_one_iff (iN n)).mp
      change QuotientGroup.mk' (Subgroup.center H) (iN n) = 1
      rw [← hProjection n, hnA, map_one]
    apply Subgroup.mem_center_iff.mpr
    intro m
    apply hiN
    simpa only [map_mul] using Subgroup.mem_center_iff.mp hnH (iN m)
  · intro hn
    change originalSimpleProjection N kappa n = 1
    apply Subtype.ext
    apply haPoint
    change aPoint (kappa n.val) = aPoint 1
    rw [hProjection n, map_one]
    apply (QuotientGroup.eq_one_iff (iN n)).mpr
    rw [← hCentreInclusion ⟨n, hn⟩]
    exact (iNZ ⟨n, hn⟩).property

/-- The actual simple image is normal in the full adjoint fixed group because
it is the image of the GIVEN normal N under the surjective regular projection. -/
private theorem originalSimpleImage_normal
    {G A : Type} [Group G] [Group A]
    (N : Subgroup G) [N.Normal]
    (kappa : G →* A) (hkappa : Function.Surjective kappa) :
    (N.map kappa).Normal :=
  Subgroup.Normal.map (inferInstance : N.Normal) kappa hkappa

private theorem originalSimpleProjection_conj
    {G A : Type} [Group G] [Group A]
    (N : Subgroup G) [N.Normal]
    (kappa : G →* A) [(N.map kappa).Normal]
    (g : G) (n : N) :
    originalSimpleProjection N kappa (MulAut.conjNormal g n) =
      MulAut.conjNormal (kappa g) (originalSimpleProjection N kappa n) := by
  apply Subtype.ext
  change kappa (g * n.val * g⁻¹) = kappa g * kappa n.val * (kappa g)⁻¹
  simp only [map_mul, map_inv]

/-- Equality of the two actual conjugation actions follows on the surjective
simple image; no action equality is an input. -/
private theorem originalDescent_conj
    {G A : Type} [Group G] [Group A]
    (N : Subgroup G) [N.Normal]
    (kappa : G →* A) [(N.map kappa).Normal]
    (hker : (originalSimpleProjection N kappa).ker = Subgroup.center N)
    (g : G) :
    CenterQuotientAutomorphisms.automorphismHom
      (originalSimpleProjection N kappa)
      (originalSimpleProjection_surjective N kappa) hker
      (MulAut.conjNormal g) = MulAut.conjNormal (kappa g) := by
  apply MulEquiv.ext
  intro s
  obtain ⟨n, rfl⟩ := originalSimpleProjection_surjective N kappa s
  rw [CenterQuotientAutomorphisms.automorphismHom_projection]
  exact originalSimpleProjection_conj N kappa g n
/-- Small faithful-image application. In the original caller hgen is the
precise GLS statement on the interpreted standard adjoint model; it is not a
public hypothesis on arbitrary N or on its selected character. -/
private theorem faithful_two_generator_transfer
    {B C : Type} [Group B] [Group C]
    (d : B →* C) (hd : Function.Injective d)
    (I : Subgroup B) (J : Subgroup C) (hIJ : I.map d = J)
    (phi gamma : B)
    (hgen : J ⊔ Subgroup.closure ({d phi, d gamma} : Set C) = ⊤) :
    I ⊔ Subgroup.closure ({phi, gamma} : Set B) = ⊤ := by
  have himage :
      (I ⊔ Subgroup.closure ({phi, gamma} : Set B)).map d = ⊤ := by
    rw [Subgroup.map_sup, hIJ, MonoidHom.map_closure]
    simpa only [Set.image_insert_eq, Set.image_singleton] using hgen
  apply top_unique
  intro b _
  have hb : d b ∈ (I ⊔ Subgroup.closure ({phi, gamma} : Set B)).map d := by
    rw [himage]
    trivial
  obtain ⟨v, hv, he⟩ := hb
  exact hd he ▸ hv

/-- Replace the raw pinned generators by the actual corrected generators.
The correction equations and pair membership are derived before this call. -/
private theorem corrected_two_generator_factorization
    {G : Type} [Group G]
    (I P : Subgroup G) [I.Normal]
    (phi gamma ap ag cp cg : G)
    (hcp : cp ∈ I) (hcg : cg ∈ I)
    (hap : ap = cp * phi) (hag : ag = cg * gamma)
    (hp : ap ∈ P) (hg : ag ∈ P)
    (hgen : I ⊔ Subgroup.closure ({phi, gamma} : Set G) = ⊤) :
    ∀ a : G, ∃ i ∈ I, ∃ b ∈ P, a = i * b := by
  have hphi : phi ∈ I ⊔ P := by
    have heq : cp⁻¹ * ap = phi := by rw [hap, inv_mul_cancel_left]
    rw [← heq]
    exact (I ⊔ P).mul_mem
      ((le_sup_left : I ≤ I ⊔ P) (I.inv_mem hcp))
      ((le_sup_right : P ≤ I ⊔ P) hp)
  have hgamma : gamma ∈ I ⊔ P := by
    have heq : cg⁻¹ * ag = gamma := by rw [hag, inv_mul_cancel_left]
    rw [← heq]
    exact (I ⊔ P).mul_mem
      ((le_sup_left : I ≤ I ⊔ P) (I.inv_mem hcg))
      ((le_sup_right : P ≤ I ⊔ P) hg)
  have hclosure : Subgroup.closure ({phi, gamma} : Set G) ≤ I ⊔ P := by
    apply (Subgroup.closure_le (I ⊔ P)).mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact hphi
    · rcases Set.mem_singleton_iff.mp ha with rfl
      exact hgamma
  have htop : (⊤ : Subgroup G) ≤ I ⊔ P := by
    rw [← hgen]
    exact sup_le le_sup_left hclosure
  intro a
  obtain ⟨i, hi, b, hb, he⟩ := Subgroup.mem_sup_of_normal_left.mp (htop (by trivial : a ∈ ⊤))
  exact ⟨i, hi, b, hb, he.symm⟩

private theorem faithful_regular_normal
    {B C : Type} [Group B] [Group C]
    (d : B →* C) (hd : Function.Injective d)
    (I : Subgroup B) (J : Subgroup C) [J.Normal]
    (hIJ : I.map d = J) : I.Normal := by
  have hnormal : (I.map d).Normal := hIJ.symm ▸ (inferInstance : J.Normal)
  exact Subgroup.Normal.of_map_injective hd hnormal

private def literalImageEquiv
    {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (S : Subgroup A) (T : Subgroup B)
    (hImage : S.map e.toMonoidHom = T) : S ≃* T :=
  (e.subgroupMap S).trans (MulEquiv.subgroupCongr hImage)

private theorem literalImageEquiv_conjugation
    {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (S : Subgroup A) (T : Subgroup B) [S.Normal] [T.Normal]
    (hImage : S.map e.toMonoidHom = T) (a : A) (s : S) :
    literalImageEquiv e S T hImage (MulAut.conjNormal a s) =
      MulAut.conjNormal (e a) (literalImageEquiv e S T hImage s) := by
  apply Subtype.ext
  change e (a * s.val * a⁻¹) = e a * e s.val * (e a)⁻¹
  simp only [map_mul, map_inv]

private theorem literalImageEquiv_conjugation_aut
    {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (S : Subgroup A) (T : Subgroup B) [S.Normal] [T.Normal]
    (hImage : S.map e.toMonoidHom = T) (a : A) :
    MulAut.congr (literalImageEquiv e S T hImage) (MulAut.conjNormal a) =
      MulAut.conjNormal (e a) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨s, rfl⟩ := (literalImageEquiv e S T hImage).surjective t
  change literalImageEquiv e S T hImage
    (MulAut.conjNormal a ((literalImageEquiv e S T hImage).symm
      (literalImageEquiv e S T hImage s))) = _
  rw [(literalImageEquiv e S T hImage).symm_apply_apply]
  exact literalImageEquiv_conjugation e S T hImage a s

/-- The actual regular conjugations become precisely the standard
inner-diagonal image; surjectivity is only for kappa, not for rational Spin. -/
private theorem standard_regular_image
    {G A B : Type} [Group G] [Group A] [Group B]
    (N : Subgroup G) [N.Normal] (kappa : G →* A)
    (hkappa : Function.Surjective kappa) [(N.map kappa).Normal]
    (hker : (originalSimpleProjection N kappa).ker = Subgroup.center N)
    (eA : A ≃* B) (S0 : Subgroup B) [S0.Normal]
    (hImage : (N.map kappa).map eA.toMonoidHom = S0) :
    (MulAut.conjNormal : G →* MulAut N).range.map
      ((MulAut.congr (literalImageEquiv eA (N.map kappa) S0 hImage)).toMonoidHom.comp
        (CenterQuotientAutomorphisms.automorphismHom
          (originalSimpleProjection N kappa)
          (originalSimpleProjection_surjective N kappa) hker)) =
      (MulAut.conjNormal : B →* MulAut S0).range := by
  let d := CenterQuotientAutomorphisms.automorphismHom
    (originalSimpleProjection N kappa)
    (originalSimpleProjection_surjective N kappa) hker
  let eS := literalImageEquiv eA (N.map kappa) S0 hImage
  have hconj (g : G) : MulAut.congr eS (d (MulAut.conjNormal g)) =
      MulAut.conjNormal (eA (kappa g)) := by
    rw [originalDescent_conj N kappa hker]
    exact literalImageEquiv_conjugation_aut eA (N.map kappa) S0 hImage (kappa g)
  ext a
  constructor
  · rintro ⟨b, ⟨g, rfl⟩, rfl⟩
    exact ⟨eA (kappa g), (hconj g).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨v, rfl⟩ := eA.surjective b
    obtain ⟨g, rfl⟩ := hkappa v
    exact ⟨MulAut.conjNormal g, ⟨g, rfl⟩, hconj g⟩


/-! Literal fixed-image objects for the uniform published GLS input. These
definitions use the SAME pinned standard point group, not a supplied simple
carrier or an arbitrary finite-actor generation premise. Source-only draft. -/

private def standardCentreAction {H : Type} [Group H] (F : MulAut H) :
    Subgroup.center H →* Subgroup.center H :=
  (Subgroup.centerCongr F).toMonoidHom

private theorem standardCentreAction_value {H : Type} [Group H]
    (F : MulAut H) (z : Subgroup.center H) :
    F (z : H) = (standardCentreAction F z : H) := rfl

private abbrev standardAdjointFixed {H : Type} [Group H] (F : MulAut H) :=
  OddDOriginalRegularAdjointProjectionR67.Aad F.toMonoidHom
    (standardCentreAction F) (standardCentreAction_value F)

private def standardFixedProjection {H : Type} [Group H] (F : MulAut H) :
    F.toMonoidHom.eqLocus (MonoidHom.id H) →* standardAdjointFixed F where
  toFun h := ⟨QuotientGroup.mk' (Subgroup.center H) h.val, by
    change QuotientGroup.mk' (Subgroup.center H) (F h.val) =
      QuotientGroup.mk' (Subgroup.center H) h.val
    rw [show F h.val = h.val from h.property]⟩
  map_one' := Subtype.ext (map_one (QuotientGroup.mk' (Subgroup.center H)))
  map_mul' h k := Subtype.ext (map_mul (QuotientGroup.mk' (Subgroup.center H)) h.val k.val)

private abbrev standardSimpleImage {H : Type} [Group H] (F : MulAut H) :
    Subgroup (standardAdjointFixed F) := (standardFixedProjection F).range

/-- Adjoint fixedness suffices for conjugation of fixed Spin points. The lift
itself is not asserted to be fixed. -/
private theorem fixed_conjugate_of_adjoint_fixed
    {H : Type} [Group H] (F : MulAut H) (v h : H)
    (hv : QuotientGroup.mk' (Subgroup.center H) (F v) =
      QuotientGroup.mk' (Subgroup.center H) v)
    (hh : F h = h) : F (v * h * v⁻¹) = v * h * v⁻¹ := by
  have hz : v⁻¹ * F v ∈ Subgroup.center H := by
    apply (QuotientGroup.eq_one_iff (v⁻¹ * F v)).mp
    change QuotientGroup.mk' (Subgroup.center H) (v⁻¹ * F v) = 1
    rw [map_mul, map_inv, hv, inv_mul_cancel]
  have hcomm := Subgroup.mem_center_iff.mp hz h
  have hrep : F v = v * (v⁻¹ * F v) := (mul_inv_cancel_left v (F v)).symm
  rw [map_mul, map_mul, map_inv, hh, hrep]
  calc
    (v * (v⁻¹ * F v)) * h * (v * (v⁻¹ * F v))⁻¹ =
        v * ((v⁻¹ * F v) * h) * ((v⁻¹ * F v)⁻¹ * v⁻¹) := by group
    _ = v * (h * (v⁻¹ * F v)) * ((v⁻¹ * F v)⁻¹ * v⁻¹) := by rw [← hcomm]
    _ = v * h * v⁻¹ := by group

private theorem standardSimpleImage_normal {H : Type} [Group H] (F : MulAut H) :
    (standardSimpleImage F).Normal := by
  constructor
  intro a ha b
  obtain ⟨h, hh⟩ := ha
  obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) b.val
  have hvF : QuotientGroup.mk' (Subgroup.center H) (F v) =
      QuotientGroup.mk' (Subgroup.center H) v := by
    change OddDOriginalRegularAdjointProjectionR67.Fad F.toMonoidHom
      (standardCentreAction F) (standardCentreAction_value F)
      (QuotientGroup.mk' (Subgroup.center H) v) =
        QuotientGroup.mk' (Subgroup.center H) v
    rw [hv]
    exact b.property
  let u : F.toMonoidHom.eqLocus (MonoidHom.id H) :=
    ⟨v * h.val * v⁻¹, fixed_conjugate_of_adjoint_fixed F v h.val hvF h.property⟩
  refine ⟨u, Subtype.ext ?_⟩
  change QuotientGroup.mk' (Subgroup.center H) (v * h.val * v⁻¹) =
    b.val * a.val * b.val⁻¹
  rw [map_mul, map_mul, map_inv, hv]
  exact congrArg (fun z => b.val * z * b.val⁻¹) (congrArg Subtype.val hh)

private theorem centre_map_eq {H K : Type} [Group H] [Group K] (e : H ≃* K) :
    (Subgroup.center H).map e.toMonoidHom = Subgroup.center K := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (Subgroup.centerCongr e ⟨h, hh⟩).property
  · intro hx
    refine ⟨e.symm x, (Subgroup.centerCongr e.symm ⟨x, hx⟩).property, ?_⟩
    exact e.apply_symm_apply x

private def centreQuotientEquiv {H K : Type} [Group H] [Group K] (e : H ≃* K) :
    H ⧸ Subgroup.center H ≃* K ⧸ Subgroup.center K :=
  QuotientGroup.congr (Subgroup.center H) (Subgroup.center K) e (centre_map_eq e)

private theorem centreQuotientEquiv_value
    {H K : Type} [Group H] [Group K] (e : H ≃* K) (h : H) :
    centreQuotientEquiv e (QuotientGroup.mk' (Subgroup.center H) h) =
      QuotientGroup.mk' (Subgroup.center K) (e h) := rfl

private def standardFixedAction {H : Type} [Group H]
    (F a : MulAut H) (hc : Commute F a) : MulAut (standardAdjointFixed F) :=
  OddDOriginalPinnedCoordinateMapsR67.fixedRestriction
    (OddDOriginalRegularAdjointProjectionR67.Fad F.toMonoidHom
      (standardCentreAction F) (standardCentreAction_value F))
    (centreQuotientEquiv a) (by
      intro z
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) z
      change QuotientGroup.mk' (Subgroup.center H) (F (a h)) =
        QuotientGroup.mk' (Subgroup.center H) (a (F h))
      exact congrArg (QuotientGroup.mk' (Subgroup.center H))
        (congrArg (fun b : MulAut H => b h) hc.eq))

private theorem standardFixedAction_mem
    {H : Type} [Group H] (F a : MulAut H) (hc : Commute F a)
    (z : standardAdjointFixed F) (hz : z ∈ standardSimpleImage F) :
    standardFixedAction F a hc z ∈ standardSimpleImage F := by
  obtain ⟨h, rfl⟩ := hz
  have hfix : F (a h.val) = a h.val := by
    calc
      F (a h.val) = a (F h.val) := congrArg (fun b : MulAut H => b h.val) hc.eq
      _ = a h.val := congrArg a h.property
  refine ⟨⟨a h.val, hfix⟩, ?_⟩
  apply Subtype.ext
  rfl

private def standardSimpleAction
    {H : Type} [Group H] (F a : MulAut H) (hc : Commute F a) :
    MulAut (standardSimpleImage F) where
  toFun z := ⟨standardFixedAction F a hc z.val,
    standardFixedAction_mem F a hc z.val z.property⟩
  invFun z := ⟨(standardFixedAction F a hc).symm z.val, by
    have hcInv : Commute F a⁻¹ := hc.inv_right
    have hm := standardFixedAction_mem F a⁻¹ hcInv z.val z.property
    have he : standardFixedAction F a⁻¹ hcInv z.val =
        (standardFixedAction F a hc).symm z.val := by
      apply Subtype.ext
      obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) z.val.val
      change centreQuotientEquiv a⁻¹ z.val.val = (centreQuotientEquiv a).symm z.val.val
      rw [← hh]
      rfl
    exact he ▸ hm⟩
  left_inv z := by
    apply Subtype.ext
    exact (standardFixedAction F a hc).symm_apply_apply z.val
  right_inv z := by
    apply Subtype.ext
    exact (standardFixedAction F a hc).apply_symm_apply z.val
  map_mul' z w := Subtype.ext ((standardFixedAction F a hc).map_mul z.val w.val)

private def standardFrobenius {H : Type} [Group H]
    (phi gamma : MulAut H) (r : ℕ) (e : Bool) : MulAut H :=
  phi ^ r * gamma ^ e.toNat

private theorem standardFrobenius_commute_prime
    {H : Type} [Group H] (phi gamma : MulAut H)
    (hc : Commute phi gamma) (r : ℕ) (e : Bool) :
    Commute (standardFrobenius phi gamma r e) phi :=
  ((Commute.refl phi).pow_left r).mul_left (hc.symm.pow_left e.toNat)

private theorem standardFrobenius_commute_graph
    {H : Type} [Group H] (phi gamma : MulAut H)
    (hc : Commute phi gamma) (r : ℕ) (e : Bool) :
    Commute (standardFrobenius phi gamma r e) gamma :=
  (hc.pow_left r).mul_left ((Commute.refl gamma).pow_left e.toNat)

/- The following is the precise published background interface, not a claimed
inhabitant. Its H0/phi0/gamma0 are the actual standard model in PIN-P1/P2;
rank/odd-characteristic and that interpretation remain explicit in the caller.
The theorem is uniform in the positive extension degree and primal form bit.
It never mentions the given N, its selected character, radical or pair. -/
def StandardAdjointAutomorphismInput
    {H0 : Type} [Group H0] (n p : ℕ)
    (phi0 gamma0 : MulAut H0) (hcomm : Commute phi0 gamma0) : Prop :=
  5 ≤ n → Odd p → ∀ r : ℕ, 0 < r → ∀ e : Bool,
    let F0 := standardFrobenius phi0 gamma0 r e
    letI : (standardSimpleImage F0).Normal := standardSimpleImage_normal F0
    let prime := standardSimpleAction F0 phi0
      (standardFrobenius_commute_prime phi0 gamma0 hcomm r e)
    let graph := standardSimpleAction F0 gamma0
      (standardFrobenius_commute_graph phi0 gamma0 hcomm r e)
    let innerDiagonal :=
      (MulAut.conjNormal : standardAdjointFixed F0 →* MulAut (standardSimpleImage F0)).range
    innerDiagonal.Normal ∧
      innerDiagonal ⊔ Subgroup.closure ({prime, graph} : Set (MulAut (standardSimpleImage F0))) = ⊤

private theorem adjoint_model_frobenius_square
    {H H0 : Type} [Group H] [Group H0]
    (FH : H →* H) (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (F0 : MulAut H0) (ePin : H ≃* H0)
    (hF : ∀ h, ePin (FH h) = F0 (ePin h)) (z : H ⧸ Subgroup.center H) :
    centreQuotientEquiv ePin (OddDOriginalRegularAdjointProjectionR67.Fad FH FZ hFZ z) =
      OddDOriginalRegularAdjointProjectionR67.Fad F0.toMonoidHom
        (standardCentreAction F0) (standardCentreAction_value F0)
        (centreQuotientEquiv ePin z) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) z
  change QuotientGroup.mk' (Subgroup.center H0) (ePin (FH h)) =
    QuotientGroup.mk' (Subgroup.center H0) (F0 (ePin h))
  rw [hF]

/-- The fixed-adjoint equivalence is constructed from the SAME point-model
equivalence and its positive Frobenius square. -/
private def adjointFixedModelEquiv
    {H H0 : Type} [Group H] [Group H0]
    (FH : H →* H) (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (F0 : MulAut H0) (ePin : H ≃* H0)
    (hF : ∀ h, ePin (FH h) = F0 (ePin h)) :
    OddDOriginalRegularAdjointProjectionR67.Aad FH FZ hFZ ≃* standardAdjointFixed F0 where
  toFun z := ⟨centreQuotientEquiv ePin z.val, by
    change OddDOriginalRegularAdjointProjectionR67.Fad F0.toMonoidHom
      (standardCentreAction F0) (standardCentreAction_value F0)
      (centreQuotientEquiv ePin z.val) = centreQuotientEquiv ePin z.val
    have hz : OddDOriginalRegularAdjointProjectionR67.Fad FH FZ hFZ z.val = z.val :=
      z.property
    rw [← adjoint_model_frobenius_square FH FZ hFZ F0 ePin hF, hz]⟩
  invFun z := ⟨(centreQuotientEquiv ePin).symm z.val, by
    change OddDOriginalRegularAdjointProjectionR67.Fad FH FZ hFZ
      ((centreQuotientEquiv ePin).symm z.val) = (centreQuotientEquiv ePin).symm z.val
    apply (centreQuotientEquiv ePin).injective
    rw [adjoint_model_frobenius_square FH FZ hFZ F0 ePin hF,
      (centreQuotientEquiv ePin).apply_symm_apply]
    exact z.property⟩
  left_inv z := Subtype.ext ((centreQuotientEquiv ePin).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((centreQuotientEquiv ePin).apply_symm_apply z.val)
  map_mul' z w := Subtype.ext ((centreQuotientEquiv ePin).map_mul z.val w.val)

private def originalToStandardFixed
    {N H H0 : Type} [Group N] [Group H] [Group H0]
    (FH : H →* H) (F0 : MulAut H0) (ePin : H ≃* H0)
    (hF : ∀ h, ePin (FH h) = F0 (ePin h))
    (iN : N →* H) (hFixed : ∀ n, FH (iN n) = iN n) :
    N →* F0.toMonoidHom.eqLocus (MonoidHom.id H0) where
  toFun n := ⟨ePin (iN n), by
    change F0 (ePin (iN n)) = ePin (iN n)
    rw [← hF, hFixed]⟩
  map_one' := Subtype.ext (by
    change ePin (iN 1) = 1
    rw [map_one, map_one])
  map_mul' n m := Subtype.ext (by
    change ePin (iN (n * m)) = ePin (iN n) * ePin (iN m)
    rw [map_mul, map_mul])

private theorem originalToStandardFixed_surjective
    {N H H0 : Type} [Group N] [Group H] [Group H0]
    (FH : H →* H) (F0 : MulAut H0) (ePin : H ≃* H0)
    (hF : ∀ h, ePin (FH h) = F0 (ePin h))
    (iN : N →* H) (hFixed : ∀ n, FH (iN n) = iN n)
    (hFixedPoints : ∀ h, FH h = h ↔ ∃ n, iN n = h) :
    Function.Surjective (originalToStandardFixed FH F0 ePin hF iN hFixed) := by
  intro h
  have hfix : FH (ePin.symm h.val) = ePin.symm h.val := by
    apply ePin.injective
    rw [hF, ePin.apply_symm_apply]
    exact h.property
  obtain ⟨n, hn⟩ := (hFixedPoints (ePin.symm h.val)).mp hfix
  refine ⟨n, Subtype.ext ?_⟩
  change ePin (iN n) = h.val
  rw [hn, ePin.apply_symm_apply]

private theorem original_standard_image_square
    {G H H0 : Type} [Group G] [Group H] [Group H0]
    (N : Subgroup G) (FH : H →* H)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (F0 : MulAut H0) (ePin : H ≃* H0)
    (hF : ∀ h, ePin (FH h) = F0 (ePin h))
    (kappa : G →* OddDOriginalRegularAdjointProjectionR67.Aad FH FZ hFZ)
    (iN : N →* H) (hFixed : ∀ n, FH (iN n) = iN n)
    (hProjection : ∀ n : N,
      (kappa n.val).val = QuotientGroup.mk' (Subgroup.center H) (iN n)) (n : N) :
    adjointFixedModelEquiv FH FZ hFZ F0 ePin hF (kappa n.val) =
      standardFixedProjection F0 (originalToStandardFixed FH F0 ePin hF iN hFixed n) := by
  apply Subtype.ext
  change centreQuotientEquiv ePin (kappa n.val).val =
    QuotientGroup.mk' (Subgroup.center H0) (ePin (iN n))
  rw [hProjection, centreQuotientEquiv_value]

private theorem original_standard_image_map
    {G H H0 : Type} [Group G] [Group H] [Group H0]
    (N : Subgroup G) (FH : H →* H)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (F0 : MulAut H0) (ePin : H ≃* H0)
    (hF : ∀ h, ePin (FH h) = F0 (ePin h))
    (kappa : G →* OddDOriginalRegularAdjointProjectionR67.Aad FH FZ hFZ)
    (iN : N →* H) (hFixed : ∀ n, FH (iN n) = iN n)
    (hFixedPoints : ∀ h, FH h = h ↔ ∃ n, iN n = h)
    (hProjection : ∀ n : N,
      (kappa n.val).val = QuotientGroup.mk' (Subgroup.center H) (iN n)) :
    (N.map kappa).map (adjointFixedModelEquiv FH FZ hFZ F0 ePin hF).toMonoidHom =
      standardSimpleImage F0 := by
  ext a
  constructor
  · rintro ⟨z, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨originalToStandardFixed FH F0 ePin hF iN hFixed ⟨g, hg⟩,
      (original_standard_image_square N FH FZ hFZ F0 ePin hF kappa iN hFixed
        hProjection ⟨g, hg⟩).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨n, rfl⟩ :=
      originalToStandardFixed_surjective FH F0 ePin hF iN hFixed hFixedPoints h
    exact ⟨kappa n.val, ⟨n.val, n.property, rfl⟩,
      original_standard_image_square N FH FZ hFZ F0 ePin hF kappa iN hFixed hProjection n⟩

/-- The selected C9 point formula, not an assumed finite-actor equality,
identifies descent with the actual standard generator. -/
private theorem original_standard_generator_square
    {G H H0 : Type} [Group G] [Group H] [Group H0]
    (N : Subgroup G) (FH : H →* H)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (F0 : MulAut H0) (ePin : H ≃* H0)
    (hF : ∀ h, ePin (FH h) = F0 (ePin h))
    (kappa : G →* OddDOriginalRegularAdjointProjectionR67.Aad FH FZ hFZ)
    (iN : N →* H) (hFixed : ∀ n, FH (iN n) = iN n)
    (hFixedPoints : ∀ h, FH h = h ↔ ∃ n, iN n = h)
    (hProjection : ∀ n : N,
      (kappa n.val).val = QuotientGroup.mk' (Subgroup.center H) (iN n))
    (hker : (originalSimpleProjection N kappa).ker = Subgroup.center N)
    (alpha : MulAut N) (alpha0 : MulAut H0) (hc : Commute F0 alpha0)
    (hpoint : ∀ n, ePin (iN (alpha n)) = alpha0 (ePin (iN n))) :
    let eA := adjointFixedModelEquiv FH FZ hFZ F0 ePin hF
    let hImage := original_standard_image_map N FH FZ hFZ F0 ePin hF
      kappa iN hFixed hFixedPoints hProjection
    let eS := literalImageEquiv eA (N.map kappa) (standardSimpleImage F0) hImage
    MulAut.congr eS
      (CenterQuotientAutomorphisms.automorphismHom
        (originalSimpleProjection N kappa)
        (originalSimpleProjection_surjective N kappa) hker alpha) =
      standardSimpleAction F0 alpha0 hc := by
  intro eA hImage eS
  apply MulEquiv.ext
  intro z
  obtain ⟨s, rfl⟩ := eS.surjective z
  obtain ⟨n, rfl⟩ := originalSimpleProjection_surjective N kappa s
  change eS (CenterQuotientAutomorphisms.automorphismHom
    (originalSimpleProjection N kappa)
    (originalSimpleProjection_surjective N kappa) hker alpha
    (eS.symm (eS (originalSimpleProjection N kappa n)))) = _
  rw [eS.symm_apply_apply, CenterQuotientAutomorphisms.automorphismHom_projection]
  apply Subtype.ext
  apply Subtype.ext
  change centreQuotientEquiv ePin (kappa (alpha n).val).val =
    centreQuotientEquiv alpha0 (centreQuotientEquiv ePin (kappa n.val).val)
  rw [hProjection, hProjection, centreQuotientEquiv_value,
    centreQuotientEquiv_value, centreQuotientEquiv_value, hpoint]


/-! Private original-generator composition. The public manuscript caller must
derive the actual kappa and all C9/B3 witness equations before applying this
lemma. None becomes an extra arbitrary actor/pair premise in that caller. -/

private theorem original_pinned_regular_factorization
    {G H H0 : Type} [Group G] [Group H] [Group H0]
    (N : Subgroup G) [N.Normal] [Group.IsPerfect N]
    (FH : H →* H) (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (phi0 gamma0 : MulAut H0) (hcomm : Commute phi0 gamma0)
    (f : ℕ) (e : Bool) (ePin : H ≃* H0)
    (hF : ∀ h, ePin (FH h) = (standardFrobenius phi0 gamma0 f e) (ePin h))
    (kappa : G →* OddDOriginalRegularAdjointProjectionR67.Aad FH FZ hFZ)
    (hkappa : Function.Surjective kappa)
    (iN : N →* H) (hiN : Function.Injective iN)
    (hFixedPoints : ∀ h, FH h = h ↔ ∃ n, iN n = h)
    (iNZ : Subgroup.center N →* Subgroup.center H)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : H) = iN (z : N))
    (hProjection : ∀ n : N,
      (kappa n.val).val = QuotientGroup.mk' (Subgroup.center H) (iN n))
    (rank p : ℕ) (hrank : 5 ≤ rank) (hp : Odd p) (hf : 0 < f)
    (hGLS : StandardAdjointAutomorphismInput rank p phi0 gamma0 hcomm)
    (U : Subgroup N) (theta : Irr U)
    (Phi Gamma AP AG : MulAut N) (BP BG : MulAut U) (aP aG : G)
    (hPhi : ∀ n, ePin (iN (Phi n)) = phi0 (ePin (iN n)))
    (hGamma : ∀ n, ePin (iN (Gamma n)) = gamma0 (ePin (iN n)))
    (hAP : ∀ n : N, (AP n).val = aP * (Phi n).val * aP⁻¹)
    (hAG : ∀ n : N, (AG n).val = aG * (Gamma n).val * aG⁻¹)
    (hBP : ∀ u : U, (BP u).val = AP u.val)
    (hBG : ∀ u : U, (BG u).val = AG u.val)
    (hThetaP : ∀ u : U, theta (BP u) = theta u)
    (hThetaG : ∀ u : U, theta (BG u) = theta u) :
    ∀ alpha : MulAut N, ∃ a : G,
      ∃ b : EmbeddedPairAutomorphismsR3.pairStabilizer U theta,
        alpha = MulAut.conjNormal a * (b : MulAut N) := by
  let F0 := standardFrobenius phi0 gamma0 f e
  have hFixed (n : N) : FH (iN n) = iN n :=
    (hFixedPoints (iN n)).mpr ⟨n, rfl⟩
  let delta := originalSimpleProjection N kappa
  have hdelta := originalSimpleProjection_surjective N kappa
  have hker : delta.ker = Subgroup.center N :=
    originalSimpleProjection_kernel N kappa
      (OddDOriginalRegularAdjointProjectionR67.Aad FH FZ hFZ).subtype
      Subtype.val_injective iN hiN iNZ hCentreInclusion hProjection
  letI : (N.map kappa).Normal := originalSimpleImage_normal N kappa hkappa
  letI : (standardSimpleImage F0).Normal := standardSimpleImage_normal F0
  let eA := adjointFixedModelEquiv FH FZ hFZ F0 ePin hF
  let hImage := original_standard_image_map N FH FZ hFZ F0 ePin hF kappa
    iN hFixed hFixedPoints hProjection
  let eS := literalImageEquiv eA (N.map kappa) (standardSimpleImage F0) hImage
  let dN := CenterQuotientAutomorphisms.automorphismHom delta hdelta hker
  let d : MulAut N →* MulAut (standardSimpleImage F0) :=
    (MulAut.congr eS).toMonoidHom.comp dN
  have hd : Function.Injective d :=
    (MulAut.congr eS).injective.comp
      (CenterQuotientAutomorphisms.automorphismHom_injective delta hdelta hker)
  let I := (MulAut.conjNormal : G →* MulAut N).range
  let J := (MulAut.conjNormal : standardAdjointFixed F0 →*
    MulAut (standardSimpleImage F0)).range
  have hIJ : I.map d = J :=
    standard_regular_image N kappa hkappa hker eA (standardSimpleImage F0) hImage
  have hP : d Phi = standardSimpleAction F0 phi0
      (standardFrobenius_commute_prime phi0 gamma0 hcomm f e) :=
    original_standard_generator_square N FH FZ hFZ F0 ePin hF kappa iN hFixed
      hFixedPoints hProjection hker Phi phi0
      (standardFrobenius_commute_prime phi0 gamma0 hcomm f e) hPhi
  have hG : d Gamma = standardSimpleAction F0 gamma0
      (standardFrobenius_commute_graph phi0 gamma0 hcomm f e) :=
    original_standard_generator_square N FH FZ hFZ F0 ePin hF kappa iN hFixed
      hFixedPoints hProjection hker Gamma gamma0
      (standardFrobenius_commute_graph phi0 gamma0 hcomm f e) hGamma
  obtain ⟨hJ, hgen0⟩ := hGLS hrank hp f hf e
  letI : J.Normal := hJ
  letI : I.Normal := faithful_regular_normal d hd I J hIJ
  have hgen : I ⊔ Subgroup.closure ({Phi, Gamma} : Set (MulAut N)) = ⊤ := by
    apply faithful_two_generator_transfer d hd I J hIJ Phi Gamma
    simpa only [hP, hG] using hgen0
  have hAPeq : AP = MulAut.conjNormal aP * Phi := by
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    exact hAP n
  have hAGeq : AG = MulAut.conjNormal aG * Gamma := by
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    exact hAG n
  have hPairP : AP ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U theta :=
    EmbeddedPairAutomorphismsR3.mem_of_equiv U theta (MulEquiv.refl U) theta
      (fun _ => rfl) AP BP hBP hThetaP
  have hPairG : AG ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U theta :=
    EmbeddedPairAutomorphismsR3.mem_of_equiv U theta (MulEquiv.refl U) theta
      (fun _ => rfl) AG BG hBG hThetaG
  intro alpha
  obtain ⟨i, hi, b, hb, he⟩ := corrected_two_generator_factorization I
    (EmbeddedPairAutomorphismsR3.pairStabilizer U theta)
    Phi Gamma AP AG (MulAut.conjNormal aP) (MulAut.conjNormal aG)
    ⟨aP, rfl⟩ ⟨aG, rfl⟩ hAPeq hAGeq hPairP hPairG hgen alpha
  obtain ⟨a, rfl⟩ := hi
  exact ⟨a, ⟨b, hb⟩, he⟩


open scoped BigOperators Matrix
open Polynomial Module
open OddDOriginalY0NaturalCoverPairingR67
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open SelectorStabilizerGeometryR2 OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalGroupR67
open OddDOriginalOrthogonalOddChainsR58 CenteredJordanSumR2 CenteredStringHermitianR2
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59

/- The three names are selected from the accepted parent's unfiltered stored
inventory. Fresh own must check their exact stored TYPE, universes and uses. -/
local macro "cachedFixedEquiv" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.fixedEquiv)).raw⟩

local macro "cachedRationalChart" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.rationalChart)).raw⟩

local macro "cachedChartTrace" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.chart_trace_cayley)).raw⟩

/-! The old prescribed-character inclusion and the actual regular quotient
identify the SAME fixed Spin and radical. These are deductions from the
literal model square, not extra subgroup/action outcomes. -/

section OriginalBinding
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalSpinRadicalThetaR58
open OddDOriginalFixedVolumeLowerR59

private theorem original_iN_spinIntoN
    {H T G : Type} [Group H] [CommGroup T] [Group G]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (N : Subgroup G)
    (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
    (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
    (hj : Function.Injective j) (iN : N →* H)
    (hModel : ∀ n : N, (model n.val).val =
      OddDOriginalBoundaryCoordinatesR57.spin j (iN n))
    (h : fixedSpin FH) :
    iN (spinIntoN j FH FT FZ hFZ hjF N model hN h) = h.val := by
  apply OddDOriginalBoundaryCoordinatesR57.spin_injective j hj
  rw [← hModel]
  exact spinIntoN_model j FH FT FZ hFZ hjF N model hN h

private theorem original_regular_symm_value
    {H T G : Type} [Group H] [CommGroup T] [Group G]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (N : Subgroup G)
    (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
    (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
    (hj : Function.Injective j) (iN : N →* H)
    (hModel : ∀ n : N, (model n.val).val =
      OddDOriginalBoundaryCoordinatesR57.spin j (iN n)) (n : N) :
    ((spinEquivN j FH FT FZ hFZ hjF N model hN hj).symm n).val = iN n := by
  let er := spinEquivN j FH FT FZ hFZ hjF N model hN hj
  have he := original_iN_spinIntoN j FH FT FZ hFZ hjF N model hN hj iN hModel
    (er.symm n)
  change iN (er (er.symm n)) = (er.symm n).val at he
  simpa only [er.apply_symm_apply] using he.symm

private theorem original_radical_image
    {H T G : Type} [Group H] [CommGroup T] [Group G]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (N : Subgroup G)
    (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
    (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
    (hj : Function.Injective j) (iN : N →* H)
    (hModel : ∀ n : N, (model n.val).val =
      OddDOriginalBoundaryCoordinatesR57.spin j (iN n))
    (U : Subgroup N) (Ubar : Subgroup H) (hU : U = Ubar.comap iN) :
    U = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN) := by
  apply Subgroup.ext
  intro n
  constructor
  · intro hn
    let er := spinEquivN j FH FT FZ hFZ hjF N model hN hj
    refine ⟨er.symm n, ?_, ?_⟩
    · change (er.symm n).val ∈ Ubar
      rw [original_regular_symm_value j FH FT FZ hFZ hjF N model hN hj iN hModel]
      exact (congrArg (fun V : Subgroup N => n ∈ V) hU).mp hn
    · exact er.apply_symm_apply n
  · rintro ⟨h, hh, rfl⟩
    rw [hU]
    change iN (spinIntoN j FH FT FZ hFZ hjF N model hN h) ∈ Ubar
    have he : iN (spinIntoN j FH FT FZ hFZ hjF N model hN h) = h.val :=
      original_iN_spinIntoN j FH FT FZ hFZ hjF N model hN hj iN hModel
        (h : fixedSpin FH)
    exact (congrArg (fun x : H => x ∈ Ubar) he).mpr hh

end OriginalBinding


/- Only the original regular/radical/chart data enter this helper. The final
prescribed-character caller derives hTrace0 from its existing ell/trace square. -/
theorem original_chart_regular_factorization
    {G HPrimal : Type} [Group G] [Group HPrimal]
    (N : Subgroup G) [N.Normal] [Group.IsPerfect N]
    (p : ℕ) [Fact p.Prime]
    {Fq : Type} [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq]
    {KCharge : Type*} [Field KCharge] [Algebra Fq KCharge]
    [Algebra.IsAlgebraic Fq KCharge]
    (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h : HPrimal, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
    (U0 : Subgroup N) (theta0 : Irr U0)
    (dim : ℕ) (pi : N →* (Matrix (Fin dim) (Fin dim) Fq)ˣ)
    (X0 : Matrix (Fin dim) (Fin dim) Fq) (psi : AddChar (ZMod p) ℂ)
    (hTrace0 : ∀ u : U0, theta0 u = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
      (X0 * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (pi u.val).val))))
    (htwo : (2 : Fq) ≠ 0) (rank fCharge : ℕ) (hn : 5 ≤ rank)
    {JChain : Type*} [Fintype JChain] [DecidableEq JChain]
    (lengths : JChain → ℕ) (coeff : JChain → Fq)
    (hcoeff : ∀ j, coeff j ≠ 0) (hodd : ∀ j, Odd (lengths j))
    (hchainDim : ∑ j, lengths j = 2 * rank)
    (C : (Matrix (Fin dim) (Fin dim) Fq)ˣ) (indexChart : Fin dim ≃ Index lengths) :
    let eN := cachedFixedEquiv iN hInjectiveN FPrimal hFixedPointsN
    let chart := cachedRationalChart C indexChart
    let piF : fixedSpin FPrimal →* (ChainMatrix (F := Fq) lengths)ˣ :=
      (Units.map chart.toMonoidHom).comp (pi.comp eN.symm.toMonoidHom)
    ∀ (Pbar Ubar : Subgroup HPrimal)
      (piK : HPrimal →* (ChainMatrix (F := KCharge) lengths)ˣ)
      (rootCount : ℕ) (xRoot : Fin rootCount → KCharge → HPrimal)
      (yRoot : Fin rootCount → KCharge → (ChainMatrix (F := KCharge) lengths)ˣ)
      (rootScale : Fin rootCount → KCharge)
      (hroot : OriginalRootInput lengths coeff hcoeff hodd FPrimal Pbar Ubar
        piK piF rootCount xRoot yRoot rootScale)
      (hRadical : U0 = Ubar.comap iN)
      (hShift : chart X0 = shiftOperator lengths Fq)
      [IsAlgClosed KCharge] [Algebra (ZMod p) KCharge]
      [IsScalarTower (ZMod p) Fq KCharge]
      (hpPrimal : Odd p) (hfPrimal : 0 < fCharge)
      (hCardPrimal : Nat.card Fq = p ^ fCharge)
      (TReg HStandard : Type) [CommGroup TReg] [Group HStandard]
      (sigmaPrime : KCharge ≃+* KCharge) (hSigmaPrime : ∀ x, sigmaPrime x = x ^ p)
      (phiPinned graphPinned : MulAut HStandard)
      (hPinnedCommute : Commute phiPinned graphPinned)
      (hPinnedGraphTwo : graphPinned ^ 2 = 1) (primalTwist : Bool)
      (piStandard : HStandard →* (ChainMatrix (F := KCharge) lengths)ˣ)
      (ePin : HPrimal ≃* HStandard)
      (Cpin Qpin : (ChainMatrix (F := KCharge) lengths)ˣ)
      (Bstandard : ChainMatrix (F := KCharge) lengths)
      (hPrimeNatural : ∀ h, piStandard (phiPinned h) =
        MatrixGraphFrobeniusR3.coefficients sigmaPrime (piStandard h))
      (hGraphNatural : ∀ h, piStandard (graphPinned h) = Qpin * piStandard h * Qpin⁻¹)
      (hPinnedCover : ∀ h, piK h = Cpin⁻¹ * piStandard (ePin h) * Cpin)
      (hPinnedGram : (gram lengths coeff).map (algebraMap Fq KCharge) =
        Cpin.val.transpose * Bstandard * Cpin.val)
      (hStandardPrime : Bstandard.map sigmaPrime = Bstandard)
      (hGraphGram : Qpin.val.transpose * Bstandard * Qpin.val = Bstandard)
      (hGraphDet : Matrix.det Qpin.val = -1) (hGraphSquare : Qpin ^ 2 = 1)
      (hGraphPrime : MatrixGraphFrobeniusR3.coefficients sigmaPrime Qpin = Qpin)
      (hPinnedBasis : MatrixGraphFrobeniusR3.coefficients
        (FiniteFieldFixedMatricesR3.qFrobeniusEquiv Fq KCharge) Cpin =
          Qpin ^ primalTwist.toNat * Cpin)
      (jReg : Subgroup.center HPrimal →* TReg)
      (FTReg : TReg →* TReg)
      (FZPrimal : Subgroup.center HPrimal →* Subgroup.center HPrimal)
      (hFZPrimal : ∀ z : Subgroup.center HPrimal,
        FPrimal (z : HPrimal) = (FZPrimal z : HPrimal))
      (hjFReg : ∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg (FZPrimal z))
      (hPinnedF : ∀ h, ePin (FPrimal h) =
        (phiPinned ^ fCharge * graphPinned ^ primalTwist.toNat) (ePin h))
      (modelReg : G ≃*
        (OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius
          jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).eqLocus
          (MonoidHom.id ((HPrimal × TReg) ⧸
            OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)))
      (hNmodel : N = (OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin
        jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).range.comap modelReg.toMonoidHom)
      (hjReg : Function.Injective jReg)
      (hModelInclusion : ∀ n : N, (modelReg n.val).val =
        OddDOriginalBoundaryCoordinatesR57.spin jReg (iN n))
      (hNaturalKernel : ∀ h, piStandard h = 1 →
        h ∈ Subgroup.center HStandard ∧ h ^ 2 = 1)
      (hGeometricOnto : ∀ M : (ChainMatrix (F := KCharge) lengths)ˣ,
        M.val.transpose * Bstandard * M.val = Bstandard →
          Matrix.det M.val = 1 → ∃ h, piStandard h = M)
      (hLangTReg : ∀ t : TReg, ∃ b : TReg, FTReg b * b⁻¹ = t)
      (hStandardGLS : StandardAdjointAutomorphismInput
        rank p phiPinned graphPinned hPinnedCommute),
    ∀ alpha : MulAut N, ∃ aReg : G,
      ∃ bPair : EmbeddedPairAutomorphismsR3.pairStabilizer U0 theta0,
        alpha = MulAut.conjNormal aReg * (bPair : MulAut N) := by
  intro eN chart piF Pbar Ubar piK rootCount xRoot yRoot rootScale hroot hRadical hShift
    algClosed algebraPK towerPFK hpPrimal hfPrimal hCardPrimal
    TReg HStandard commT groupStandard sigmaPrime hSigmaPrime phiPinned graphPinned
    hPinnedCommute hPinnedGraphTwo primalTwist piStandard ePin Cpin Qpin Bstandard
    hPrimeNatural hGraphNatural hPinnedCover hPinnedGram hStandardPrime hGraphGram
    hGraphDet hGraphSquare hGraphPrime hPinnedBasis jReg FTReg FZPrimal hFZPrimal
    hjFReg hPinnedF modelReg hNmodel hjReg hModelInclusion hNaturalKernel hGeometricOnto
    hLangTReg hStandardGLS
  have hdim : Fintype.card (Index lengths) = 2 * rank := by
    simpa only [Index, Fintype.card_sigma, Fintype.card_fin] using hchainDim
  have hImageRadical : U0 = (originalU FPrimal Ubar).map
      (spinIntoN jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg N modelReg hNmodel) :=
    original_radical_image jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg N modelReg
      hNmodel hjReg iN hModelInclusion U0 Ubar hRadical
  let radicalMap := baseRadicalMap jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg
    N modelReg hNmodel U0 Ubar hImageRadical
  have hInverseRadical (u : originalU FPrimal Ubar) :
      eN.symm u.val = (radicalMap u).val := by
    apply eN.injective
    rw [eN.apply_symm_apply]
    apply Subtype.ext
    change u.val.val = iN (spinIntoN jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg
      N modelReg hNmodel u.val)
    exact (original_iN_spinIntoN jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg
      N modelReg hNmodel hjReg iN hModelInclusion u.val).symm
  have hTraceRadical (u : originalU FPrimal Ubar) :
      theta0 (radicalMap u) = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (shiftOperator lengths Fq *
          AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))) := by
    calc
      theta0 (radicalMap u) = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
          (X0 * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
            (pi (radicalMap u).val).val))) :=
        hTrace0 (radicalMap u)
      _ = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
          (shiftOperator lengths Fq * AllCharacteristicCayleyR2.cayley
            (2 : Fq)⁻¹ (2 : Fq)⁻¹ (chart (pi (radicalMap u).val).val)))) := by
        apply congrArg (fun t : Fq => psi (Algebra.trace (ZMod p) Fq t))
        rw [← hShift]
        exact (cachedChartTrace C indexChart (X0) (pi (radicalMap u).val).val).symm
      _ = _ := by
        change _ = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
          (shiftOperator lengths Fq * AllCharacteristicCayleyR2.cayley
            (2 : Fq)⁻¹ (2 : Fq)⁻¹ (chart (pi (eN.symm u.val)).val))))
        rw [hInverseRadical]
  obtain ⟨EP, EG, PhiN, GammaN, hAll, hPair⟩ :=
    OddDOriginalPinnedRegularGeneratorsR67.original_regular_generators
      (S := JChain) (F := Fq) (K := KCharge) (H := HPrimal) (H0 := HStandard)
      (T := TReg) (G := G) (hAlgClosed := algClosed) (p := p)
      (hp := hpPrimal) (algebraPK := algebraPK) (towerPFK := towerPFK)
      (f := fCharge) (n := rank) (hf := hfPrimal)
      (hcard := hCardPrimal) (hn := hn) (lengths := lengths) (a := coeff)
      (ha := hcoeff) (hodd := hodd) (hdim := hdim)
      (sigmaP := sigmaPrime) (hSigmaP := hSigmaPrime)
      (phi0 := phiPinned) (gamma0 := graphPinned) (hcomm := hPinnedCommute)
      (hgamma2 := hPinnedGraphTwo) (e := primalTwist) (pi0 := piStandard)
      (piK := piK) (ePin := ePin) (C := Cpin) (Q := Qpin) (B0 := Bstandard)
      (hPhi0 := hPrimeNatural) (hGamma0 := hGraphNatural) (hCover := hPinnedCover)
      (hGram := hPinnedGram) (hB0 := hStandardPrime) (hQGram := hGraphGram)
      (hQdet := hGraphDet) (hQ2 := hGraphSquare) (hQPrime := hGraphPrime)
      (hBasis := hPinnedBasis) (j := jReg) (FH := FPrimal) (FT := FTReg)
      (FZ := FZPrimal) (hFZ := hFZPrimal) (hjF := hjFReg) (hPinnedF := hPinnedF)
      (N := N) (model := modelReg) (hN := hNmodel) (hj := hjReg)
      (hKernel := hNaturalKernel) (hOnto := hGeometricOnto)
      (Pbar := Pbar) (Ubar := Ubar) (piF := piF) (r := rootCount)
      (x := xRoot) (y := yRoot) (c := rootScale) (hroot := hroot)
      (Uin := U0) (hU := hImageRadical) (thetaN := theta0) (psi := psi) (htwo := htwo)
      (Xmatrix := shiftOperator lengths Fq) (hX := rfl) (hformula := hTraceRadical)
      (hLangT := hLangTReg)
  rcases hAll with
    ⟨hEP, hEG, hPrimeGram0, hGraphGram0, hGraphDet0,
      hPrimeMatrix0, hGraphMatrix0, hPrimeF0, hGraphF0, hPhiPoint,
      hGammaPoint, hPhiMatrix, hGammaMatrix, hEPGram, hEGGram, hEGDet,
      hCorrectionGram, hCorrectionOrthogonal, hCorrectionDetTwo,
      hCorrectionDet, hGraphCorrection⟩
  have hpositive : 0 < ∑ j, lengths j := by
    rw [hchainDim]
    omega
  obtain ⟨s0, hs0, hlength0⟩ := Finset.sum_pos_iff.mp hpositive
  obtain ⟨RP, hRP, hP, hGcorr, hhP, hhG, hPz, hGz, AP, AG, BP, BG,
      ⟨hAPSpin, hAGSpin, hBP, hBG, hThetaP, hThetaG⟩,
      aP, aG, tP, tG, haP, haG, hAP, hAG⟩ := hPair s0
  have hRegularValue (n : N) :
      ((spinEquivN jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg
        N modelReg hNmodel hjReg).symm n).val = iN n :=
    original_regular_symm_value jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg
      N modelReg hNmodel hjReg iN hModelInclusion n
  have hPhiN (n : N) : ePin (iN (PhiN n)) = phiPinned (ePin (iN n)) := by
    simpa only [hRegularValue] using hPhiPoint n
  have hGammaN (n : N) : ePin (iN (GammaN n)) = graphPinned (ePin (iN n)) := by
    simpa only [hRegularValue] using hGammaPoint n
  let kappaReg := OddDOriginalRegularAdjointProjectionR67.kappa
    FPrimal FZPrimal hFZPrimal jReg FTReg hjFReg modelReg
  have hKappaSurj : Function.Surjective kappaReg :=
    OddDOriginalRegularAdjointProjectionR67.kappa_surjective
      FPrimal FZPrimal hFZPrimal jReg FTReg hjFReg modelReg hLangTReg
  have hProjection (n : N) :
      (kappaReg n.val).val = QuotientGroup.mk' (Subgroup.center HPrimal) (iN n) :=
    OddDOriginalRegularAdjointProjectionR67.kappa_N_square
      FPrimal FZPrimal hFZPrimal jReg FTReg hjFReg modelReg N iN hModelInclusion n
  have hFactor := original_pinned_regular_factorization N FPrimal FZPrimal hFZPrimal
    phiPinned graphPinned hPinnedCommute fCharge primalTwist ePin hPinnedF
    kappaReg hKappaSurj iN hInjectiveN hFixedPointsN iNZ hCentreInclusion hProjection
    rank p hn hpPrimal hfPrimal hStandardGLS
    U0 theta0 PhiN GammaN AP AG BP BG aP aG hPhiN hGammaN
    hAP hAG hBP hBG hThetaP hThetaG
  exact hFactor

end Feit.OddDOriginalRegularPairFactorizationR69
