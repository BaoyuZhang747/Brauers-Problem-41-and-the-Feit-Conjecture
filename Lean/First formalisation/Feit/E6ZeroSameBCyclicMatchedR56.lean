import Feit.E6ZeroFixedCoordinateMatchedR55
import Feit.E6ZeroSameBDiagonalR55
import Feit.E6ZeroSameDiagonalCoverR55

/-! The original SAME B/Lang cyclic line in the fixed-coordinate caller.
The lower group is the literal inl cyclic subgroup, its character is the SAME
lambda transported by normalEquiv, and its distinguished element retains
both phase exponents. The actual B witness derives ambient diagonal geometry.
No second lambda or lower Y is selected; no upstairs lift power is discarded.
Actual S membership, connecting-sequence cover and pinned cover/character
population remain internal. This is a bounded original application. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSameBCyclicMatchedR56
open AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55
open E6ZeroAmbientCyclicLineR55 E6ZeroFixedCoordinateMatchedR55

variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (phi : O × P →* MulAut D)

/-- Centralization of the literal generator extends to that SAME cyclic group. -/
theorem centralizes_same_lower (a : D) (h : Ambient phi)
    (hc : Commute h (SemidirectProduct.inl a)) :
    h ∈ Subgroup.centralizer (lower phi a : Set (Ambient phi)) := by
  rw [lower_eq_zpowers]
  intro x hx
  obtain ⟨k,rfl⟩ := hx
  exact (hc.zpow_right k).symm.eq

/-- Fixed graph action on the actual a centralizes its SAME lower group. -/
theorem graph_centralizes_same_lower (a : D) (gamma : O × P)
    (hfixed : phi gamma a = a) :
    (SemidirectProduct.inr gamma : Ambient phi) ∈
      Subgroup.centralizer (lower phi a : Set (Ambient phi)) := by
  have hc : Commute (SemidirectProduct.inl a : Ambient phi)
      (SemidirectProduct.inr gamma) :=
    E6OriginalCarrierGeometryR38.commutes_outer phi a 1 gamma
      (Commute.one_left gamma) hfixed
  exact centralizes_same_lower phi a _ hc.symm

/-- Split original application: same B, a, g, lambda and full cover character. -/
theorem split_from_same_B
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
    (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)))
    (hrational : rho.val.field = ⊥)
    (alpha : Irr (D ⋊[oddAction phi] O))
    (halpha : ∀ d : D, alpha (SemidirectProduct.inl d) = rho.val d)
    (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : D) =
      a * SemidirectProduct.inl (s : D) * a⁻¹)
    (lift : Ambient phi →* MulAut Q)
    (hlift : ∀ a q, pi (lift a q) = j a (pi q))
    {Z : Type*} [Group Z] (F : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (B : Subgroup Z)
    (hFB : ∀ z ∈ B, F z ∈ B) (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (a0 a g : D) (b : Z) (ha0 : i a0 ∈ B) (hb : b ∈ B)
    (ha : i a = b * i a0 * b⁻¹) (hg : i g = LangNormCarrier.lift F b)
    (haS : a ∈ S)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded phi S))
    (field graph : O × P) (p : ℕ)
    (hfieldDelta : ∀ d ∈ Delta, phi field d = d ^ p)
    (hgraphDelta : ∀ d ∈ Delta, phi graph d = d⁻¹)
    (hgraphA : phi graph a = a)
    (hhA : Commute (sameLift phi g field) (SemidirectProduct.inl a))
    (kappa r f : ℕ) [NeZero f]
    (coords : O × P ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hgraphCoord : coords graph = (1,Multiplicative.ofAdd 1))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1,1))
    (hhgraph : Commute (sameLift phi g field) (pureActor phi graph))
    (hpower : sameLift phi g field ^ f = SemidirectProduct.inl ((a ^ kappa) ^ r))
    (lambda : Subgroup.zpowers a →* ℂˣ)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun x => (lambda x : ℂ)) = K)
    (zeta : cyclotomicClosureˣ) (htE : (zeta : ℂ) ∈ E)
    (hrootPower : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f =
      lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ kappa) ^ r))
    (hXE : X.val.field ≤ E)
    (hA : BrauerRealisationInput (Ambient phi))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val)
      (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha)
      K (hKE.trans hE) (rational_base_bound phi rho.val hrational K) hA tau
      (QuotientGroup.mk' (normalN phi) (pureActor phi field)) =
        CyclotomicKummerCocycle.complexRatio zeta tau.val)
    (hgraphReturn : CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val)
      (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha)
      K (hKE.trans hE) (rational_base_bound phi rho.val hrational K) hA tau
      (QuotientGroup.mk' (normalN phi) (pureActor phi graph)) = 1) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨hc,hd,hhD,hgD⟩ := E6ZeroSameBDiagonalR55.same_B_ambient_diagonal_data
    F phi i hi B hFB Delta hcentralB hinter a0 a g b ha0 hb ha hg
    field graph p hfieldDelta hgraphDelta
  have hLS : lower phi a ≤ embedded phi S :=
    Subgroup.map_mono (Subgroup.zpowers_le.mpr haS)
  have hDD : Delta.map (SemidirectProduct.inl : D →* Ambient phi) ≤ normalN phi := by
    rw [normalN_eq_range]
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨d,rfl⟩
  have hSDelta : S ⊔ Delta = ⊤ := by
    simpa only [hkerS,hDelta] using
      (E6ZeroSameDiagonalCoverR55.same_diagonal_covers boundary torus connecting
        hnaturality honto hcard threeSylow)
  have hcover : embedded phi S ⊔ Delta.map SemidirectProduct.inl = normalN phi := by
    rw [normalN_eq_range]
    change S.map (SemidirectProduct.inl : D →* Ambient phi) ⊔
      Delta.map SemidirectProduct.inl = SemidirectProduct.inl.range
    rw [← Subgroup.map_sup,hSDelta]
    exact SemidirectProduct.inl.range_eq_map.symm
  have hhL := centralizes_same_lower phi a (sameLift phi g field) hhA
  have hgL := graph_centralizes_same_lower phi a graph hgraphA
  let c : lower phi a := (generator phi a ^ kappa) ^ r
  have hcval : (c : Ambient phi) = SemidirectProduct.inl ((a ^ kappa) ^ r) := by
    change ((SemidirectProduct.inl a : Ambient phi) ^ kappa) ^ r = _
    rw [map_pow,map_pow]
  have hLF : characterField (fun x => (line phi a lambda x : ℂ)) = K :=
    (line_field phi a lambda).trans hLambda
  have hLP : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f =
      line phi a lambda c :=
    hrootPower.trans (line_power_value phi a lambda kappa r).symm
  have hp : sameLift phi g field ^ f = (c : Ambient phi) := hpower.trans hcval.symm
  exact split_from_coordinates S phi pi hpi hker chi hcentral rho hrational alpha halpha X
    j hj hjsurj hconj lift hlift f coords graph field hgraphCoord hfieldCoord g
    (lower phi a) (Delta.map SemidirectProduct.inl) hLS hDD hcover hc hd hnoncomm
    hgL hgD hhL hhD hhgraph c hp (line phi a lambda) K E hKE hE hLF zeta htE hLP hXE
    hA hSub hBB hBU tau hrelativeGen hphase hgraphReturn

/-- Twisted original application retains c*gamma upstairs and the same cyclic line. -/
theorem twisted_from_same_B
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
    (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)))
    (hrational : rho.val.field = ⊥)
    (alpha : Irr (D ⋊[oddAction phi] O))
    (halpha : ∀ d : D, alpha (SemidirectProduct.inl d) = rho.val d)
    (X : CharacterExtensions (middleL phi) (middleCharacter phi alpha))
    (j : Ambient phi →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ a s, SemidirectProduct.inl ((j a s : S) : D) =
      a * SemidirectProduct.inl (s : D) * a⁻¹)
    (lift : Ambient phi →* MulAut Q)
    (hlift : ∀ a q, pi (lift a q) = j a (pi q))
    {Z : Type*} [Group Z] (F : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (B : Subgroup Z)
    (hFB : ∀ z ∈ B, F z ∈ B) (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (a0 a g : D) (b : Z) (ha0 : i a0 ∈ B) (hb : b ∈ B)
    (ha : i a = b * i a0 * b⁻¹) (hg : i g = LangNormCarrier.lift F b)
    (haS : a ∈ S)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded phi S))
    (field graph : O × P) (p : ℕ)
    (hfieldDelta : ∀ d ∈ Delta, phi field d = d ^ p)
    (hgraphDelta : ∀ d ∈ Delta, phi graph d = d⁻¹)
    (hgraphA : phi graph a = a)
    (hhA : Commute (sameLift phi g field) (SemidirectProduct.inl a))
    (kappa r f : ℕ) [NeZero f]
    (coords : O × P ≃* Multiplicative (ZMod (2*f)))
    (hfieldCoord : coords field = Multiplicative.ofAdd 1)
    (hgraph2 : (pureActor phi graph) ^ 2 = 1)
    (hpower : sameLift phi g field ^ f =
      SemidirectProduct.inl ((a ^ kappa) ^ r) * pureActor phi graph)
    (lambda : Subgroup.zpowers a →* ℂˣ)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
    (hLambda : characterField (fun x => (lambda x : ℂ)) = K)
    (zeta : cyclotomicClosureˣ) (htE : (zeta : ℂ) ∈ E)
    (hrootPower : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f =
      lambda ((⟨a, Subgroup.mem_zpowers a⟩ ^ kappa) ^ r))
    (hXE : X.val.field ≤ E)
    (hA : BrauerRealisationInput (Ambient phi))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hrelativeGen : Subgroup.zpowers
      (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : CyclicNormExtensionReturns.returnLine (normalN phi) (bottomCharacter phi rho.val)
      (SourceAbelianTwoTheoremR2.sameOriginalExtension phi rho.val alpha X halpha)
      K (hKE.trans hE) (rational_base_bound phi rho.val hrational K) hA tau
      (QuotientGroup.mk' (normalN phi) (pureActor phi field)) =
        CyclotomicKummerCocycle.complexRatio zeta tau.val)
    : ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨hc,hd,hhD,hgD⟩ := E6ZeroSameBDiagonalR55.same_B_ambient_diagonal_data
    F phi i hi B hFB Delta hcentralB hinter a0 a g b ha0 hb ha hg
    field graph p hfieldDelta hgraphDelta
  have hLS : lower phi a ≤ embedded phi S :=
    Subgroup.map_mono (Subgroup.zpowers_le.mpr haS)
  have hDD : Delta.map (SemidirectProduct.inl : D →* Ambient phi) ≤ normalN phi := by
    rw [normalN_eq_range]
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨d,rfl⟩
  have hSDelta : S ⊔ Delta = ⊤ := by
    simpa only [hkerS,hDelta] using
      (E6ZeroSameDiagonalCoverR55.same_diagonal_covers boundary torus connecting
        hnaturality honto hcard threeSylow)
  have hcover : embedded phi S ⊔ Delta.map SemidirectProduct.inl = normalN phi := by
    rw [normalN_eq_range]
    change S.map (SemidirectProduct.inl : D →* Ambient phi) ⊔
      Delta.map SemidirectProduct.inl = SemidirectProduct.inl.range
    rw [← Subgroup.map_sup,hSDelta]
    exact SemidirectProduct.inl.range_eq_map.symm
  have hhL := centralizes_same_lower phi a (sameLift phi g field) hhA
  have hgL := graph_centralizes_same_lower phi a graph hgraphA
  let c : lower phi a := (generator phi a ^ kappa) ^ r
  have hcval : (c : Ambient phi) = SemidirectProduct.inl ((a ^ kappa) ^ r) := by
    change ((SemidirectProduct.inl a : Ambient phi) ^ kappa) ^ r = _
    rw [map_pow,map_pow]
  have hLF : characterField (fun x => (line phi a lambda x : ℂ)) = K :=
    (line_field phi a lambda).trans hLambda
  have hLP : (Units.map cyclotomicClosure.subtype.toMonoidHom zeta) ^ f =
      line phi a lambda c :=
    hrootPower.trans (line_power_value phi a lambda kappa r).symm
  have hp : sameLift phi g field ^ f = (c : Ambient phi) * pureActor phi graph := by
    rw [hcval]
    exact hpower
  have hcGamma : Commute (c : Ambient phi) (pureActor phi graph) :=
    Subgroup.mem_centralizer_iff.mp hgL c c.property
  obtain ⟨Y,hY,hYgen,hGamma,hYgamma,P,hPF,hPD⟩ :=
    twisted_from_coordinates S phi pi hpi hker chi hcentral rho hrational alpha halpha X
      j hj hjsurj hconj lift hlift (lower phi a) (Delta.map SemidirectProduct.inl)
      hLS hDD hcover hc hd hnoncomm f coords field hfieldCoord g (pureActor phi graph) c
      hhL hhD hgraph2 hcGamma hp (line phi a lambda) K E hKE hE hLF zeta htE hLP hXE
      hA hSub hBB hBU tau hrelativeGen hphase
  exact ⟨P,hPF,hPD⟩

end Feit.E6ZeroSameBCyclicMatchedR56
