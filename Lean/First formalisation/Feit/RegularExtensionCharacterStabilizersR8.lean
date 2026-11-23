import Feit.RegularCharacterSeriesSupplementR7
import Feit.SelectorStabilizerGeometryR2

/-! Character stabilizers inside the actual regular extension, retaining its
conjugation kernel. A proved ambient supplement yields the character-stabilizer
supplement. Whole-action covariance identifies the lower stabilizer with the
literal intersection. No faithful action or scalar-surjectivity is assumed. -/
noncomputable section
namespace Feit.RegularExtensionCharacterStabilizersR8
variable (N G : Type) [Group N] [Group G]
  (j : N →* G) (hj : Function.Injective j) (a : G →* MulAut N)
  (hsquare : ∀(g : G)(x : N),j (a g x)=g*j x*g⁻¹)

def upper (chi : Irr N) : Subgroup G :=
  (SelectorStabilizerGeometryR2.automorphisms chi).comap a

def lower (chi : Irr N) (B0 : Subgroup G) : Subgroup G := upper N G a chi ⊓ B0

@[simp] theorem mem_upper (chi : Irr N) (g : G) :
    g∈upper N G a chi ↔ Irr.automorphism (a g) chi=chi := Iff.rfl

include hj hsquare in
theorem inner_le (chi : Irr N) : j.range≤upper N G a chi := by
  rintro g ⟨n,rfl⟩
  exact RegularCharacterSeriesSupplementR7.inner_character N G j hj a hsquare n chi

theorem kernel_le (chi : Irr N) : a.ker≤upper N G a chi := by
  intro g hg
  change Irr.automorphism (a g) chi=chi
  change a g=1 at hg
  rw [hg,Irr.automorphism_one]

include hj hsquare in
theorem exists_lower_factor (chi : Irr N) (B0 : Subgroup G)
    (hcover : ∀g : G,∃(n : N)(b : B0),j n*b.val=g)
    (g : upper N G a chi) :
    ∃(n : N)(b : lower N G a chi B0),j n*b.val=g.val := by
  obtain ⟨n,b,hb⟩ := hcover g.val
  have hbchi : b.val∈upper N G a chi := by
    have hg := g.property
    change Irr.automorphism (a g.val) chi=chi at hg
    rw [←hb,RegularCharacterSeriesSupplementR7.product_character N G j hj a hsquare] at hg
    exact hg
  exact ⟨n,⟨b.val,hbchi,b.property⟩,hb⟩

include hj hsquare in
theorem upper_eq_sup (chi : Irr N) (B0 : Subgroup G)
    (hcover : ∀g : G,∃(n : N)(b : B0),j n*b.val=g) :
    upper N G a chi=j.range⊔lower N G a chi B0 := by
  apply le_antisymm
  · intro g hg
    obtain ⟨n,b,hb⟩ := exists_lower_factor N G j hj a hsquare chi B0 hcover ⟨g,hg⟩
    change j n*b.val=g at hb
    rw [←hb]
    exact (j.range⊔lower N G a chi B0).mul_mem
      ((show j.range≤j.range⊔lower N G a chi B0 from le_sup_left) ⟨n,rfl⟩)
      ((show lower N G a chi B0≤j.range⊔lower N G a chi B0 from le_sup_right) b.property)
  · exact sup_le (inner_le N G j hj a hsquare chi) inf_le_left

variable (M : Type) [Group M]

def betaStabilizer (B0 : Subgroup G) (b : B0→*MulAut M) (beta : Irr M) : Subgroup G :=
  ((SelectorStabilizerGeometryR2.automorphisms beta).comap b).map B0.subtype

theorem betaStabilizer_eq_lower (chi : Irr N) (B0 : Subgroup G)
    (b : B0→*MulAut M) (beta : Irr M)
    (hwhole : ∀x : B0,Irr.automorphism (a x.val) chi=chi ↔Irr.automorphism (b x) beta=beta) :
    betaStabilizer G M B0 b beta=lower N G a chi B0 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(hwhole y).mpr hy,y.property⟩
  · rintro ⟨hchi,hB⟩
    exact ⟨⟨x,hB⟩,(hwhole ⟨x,hB⟩).mp hchi,rfl⟩

include hj hsquare in
theorem upper_eq_inner_beta (chi : Irr N) (B0 : Subgroup G)
    (hcover : ∀g : G,∃(n : N)(x : B0),j n*x.val=g)
    (b : B0→*MulAut M) (beta : Irr M)
    (hwhole : ∀x : B0,Irr.automorphism (a x.val) chi=chi ↔Irr.automorphism (b x) beta=beta) :
    upper N G a chi=j.range⊔betaStabilizer G M B0 b beta := by
  rw [betaStabilizer_eq_lower N G a M chi B0 b beta hwhole]
  exact upper_eq_sup N G j hj a hsquare chi B0 hcover

end Feit.RegularExtensionCharacterStabilizersR8
