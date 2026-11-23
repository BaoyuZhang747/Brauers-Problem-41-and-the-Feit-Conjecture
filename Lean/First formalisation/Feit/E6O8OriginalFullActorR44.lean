import Feit.RegularSemilinearCoverR8
import Feit.RegularExtensionCharacterStabilizersR8
import Feit.MatchedRealizationOriginalCoordinatesR2

/-! Bind the O8 actor to the ORIGINAL character, without an inflation or
central-triviality hypothesis. The same regular embedding and field/graph
actions construct the semidirect action. A is DEFINED as the actual chi
stabilizer preimage and the normal subgroup is the literal embedded N.
Retained natural outer-action surjectivity and kernel lemmas then identify
the full actor image and scalar coordinates. No full-stabilizer equality
or centralizer-coordinate conclusion is an input. The structural natural
action/outer quotient dictionaries remain precisely cited background.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E6O8OriginalFullActorR44
open RegularSemilinearExtensionR8 SelectorStabilizerGeometryR2

variable {N V E O : Type} [Group N] [Group V] [Group E] [Group O]
  (j : N →* V) (c : V →* MulAut N) (rho : E →* MulAut V)
  (b : E →* MulAut N) (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))
  (chi : Irr N)

local notation "act" => action j c rho b hj hc hb

def actor : Subgroup (V ⋊[rho] E) :=
  RegularExtensionCharacterStabilizersR8.upper N (V ⋊[rho] E) act chi

def normalEmbedding : N →* actor j c rho b hj hc hb chi :=
  (special j rho).codRestrict (actor j c rho b hj hc hb chi) (fun n => by
    change act (special j rho n) ∈ automorphisms chi
    rw [action_special]
    exact inner_le_automorphisms chi ⟨n, rfl⟩)

theorem normalEmbedding_injective :
    Function.Injective (normalEmbedding j c rho b hj hc hb chi) := by
  intro n m he
  exact special_injective j rho hj (congrArg Subtype.val he)

def normal : Subgroup (actor j c rho b hj hc hb chi) :=
  (normalEmbedding j c rho b hj hc hb chi).range

instance normal_normal : (normal j c rho b hj hc hb chi).Normal where
  conj_mem := by
    rintro x ⟨n, rfl⟩ a
    refine ⟨act a.val n, ?_⟩
    apply Subtype.ext
    exact special_conjugation j c rho b hj hc hb a.val n

def normalEquiv : N ≃* normal j c rho b hj hc hb chi :=
  MulEquiv.ofBijective (normalEmbedding j c rho b hj hc hb chi).rangeRestrict
    ⟨fun _ _ he => normalEmbedding_injective j c rho b hj hc hb chi
      (congrArg Subtype.val he),
      (normalEmbedding j c rho b hj hc hb chi).rangeRestrict_surjective⟩

theorem normal_right (n : normal j c rho b hj hc hb chi) : n.val.val.right = 1 := by
  obtain ⟨x, hx⟩ := n.property
  exact congrArg (fun a : actor j c rho b hj hc hb chi => a.val.right) hx.symm

theorem normal_conjugation (a : actor j c rho b hj hc hb chi) (n : N) :
    conjugationAction (normal j c rho b hj hc hb chi) a
      (normalEquiv j c rho b hj hc hb chi n) =
        normalEquiv j c rho b hj hc hb chi (act a.val n) := by
  apply Subtype.ext
  apply Subtype.ext
  exact (special_conjugation j c rho b hj hc hb a.val n).symm

theorem transported_conjugation (a : actor j c rho b hj hc hb chi) :
    MulAut.congr (normalEquiv j c rho b hj hc hb chi).symm
      (conjugationAction (normal j c rho b hj hc hb chi) a) = act a.val := by
  ext n
  change (normalEquiv j c rho b hj hc hb chi).symm
    (conjugationAction (normal j c rho b hj hc hb chi) a
      (normalEquiv j c rho b hj hc hb chi n)) = act a.val n
  rw [normal_conjugation, MulEquiv.symm_apply_apply]

variable (pi : MulAut N →* O) (hker : pi.ker = c.range)
  (hsurj : Function.Surjective (pi.comp b))

include hker hsurj in
/-- The full original chi stabilizer, with no restriction on its central character. -/
theorem full_actor_image :
    (conjugationImage (normal j c rho b hj hc hb chi)).map
      (MulAut.congr (normalEquiv j c rho b hj hc hb chi).symm).toMonoidHom =
        automorphisms chi := by
  apply le_antisymm
  · rintro a ⟨g, ⟨x, rfl⟩, rfl⟩
    change MulAut.congr (normalEquiv j c rho b hj hc hb chi).symm
      (conjugationAction (normal j c rho b hj hc hb chi) x) ∈ automorphisms chi
    rw [transported_conjugation]
    exact x.property
  · intro a ha
    obtain ⟨x, hx⟩ := action_surjective j c rho b hj hc hb pi hker hsurj a
    let xA : actor j c rho b hj hc hb chi := ⟨x, by
      change act x ∈ automorphisms chi
      rw [hx]
      exact ha⟩
    refine ⟨conjugationAction (normal j c rho b hj hc hb chi) xA, ⟨xA, rfl⟩, ?_⟩
    change MulAut.congr (normalEquiv j c rho b hj hc hb chi).symm
      (conjugationAction (normal j c rho b hj hc hb chi) xA) = a
    rw [transported_conjugation]
    exact hx

/-- Full centralizer elements are in the SAME natural action kernel. -/
theorem centralizer_action_trivial
    (z : Subgroup.centralizer (normal j c rho b hj hc hb chi : Set (actor j c rho b hj hc hb chi))) :
    act z.val.val = 1 := by
  have hz : z.val.val ∈ Subgroup.centralizer ((special j rho).range : Set (V ⋊[rho] E)) := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact congrArg Subtype.val (z.property
      (normalEmbedding j c rho b hj hc hb chi n) ⟨n, rfl⟩)
  rw [RegularSemilinearCoverR8.centralizer_special j c rho b hj hc hb] at hz
  exact hz

/-- The actual regular/outer kernel theorem supplies both scalar coordinates. -/
theorem centralizer_coordinates
    (hc0 : ∀ v, pi (c v) = 1) (hfaith : Function.Injective (pi.comp b))
    (z : Subgroup.centralizer (normal j c rho b hj hc hb chi : Set (actor j c rho b hj hc hb chi))) :
    z.val.val.right = 1 ∧ c z.val.val.left = 1 := by
  have hz : z.val.val ∈ (action j c rho b hj hc hb).ker :=
    centralizer_action_trivial j c rho b hj hc hb chi z
  rw [action_kernel j c rho b hj hc hb pi hc0 hfaith] at hz
  obtain ⟨v, hv, he⟩ := hz
  have hr := congrArg SemidirectProduct.right he
  have hl := congrArg SemidirectProduct.left he
  refine ⟨hr.symm, ?_⟩
  change v = z.val.val.left at hl
  rw [← hl]
  exact hv

variable (theta : OrdinaryIrreducibleCharacter (normal j c rho b hj hc hb chi))
  (htheta : ∀ n, theta.character n = chi.realization.character
    ((normalEquiv j c rho b hj hc hb chi).symm n))

/-- Reuse the constructed matched pair in the ORIGINAL N coordinates.
This is an output transport; no matched relation is a cited source premise. -/
def originalRealization
    (P : CyclotomicMatchedPairRealization (normal j c rho b hj hc hb chi) theta
      (conjugationImage (normal j c rho b hj hc hb chi))) :
    CyclotomicMatchedPairRealization N chi.realization (automorphisms chi) :=
  P.originalCoordinates (normalEquiv j c rho b hj hc hb chi).symm chi.realization
    (automorphisms chi) htheta (full_actor_image j c rho b hj hc hb chi pi hker hsurj)

@[simp] theorem originalRealization_lower_field
    (P : CyclotomicMatchedPairRealization (normal j c rho b hj hc hb chi) theta
      (conjugationImage (normal j c rho b hj hc hb chi))) :
    (originalRealization j c rho b hj hc hb chi pi hker hsurj theta htheta P).pair.alpha.field =
      P.pair.alpha.field := rfl

end Feit.E6O8OriginalFullActorR44
