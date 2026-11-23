import Feit.EvenDTrialityToralFullStabilizerR44
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-! The original toral A=A3 outer-image deduction. The original character
stabilizer contains the whole graph-three factor, is contained in the
field-times-graph-three subgroup, and has a cyclic field projection. These
are the exact Case 3 subgroup data, not the desired image of the constructed
complement. The pure outer coordinates of the SAME corrected field and
triality generators imply that their generated subgroup has exactly this
stabilizer image. The retained native full-actor connection then applies.

The outer coordinate embedding and character-series/case data remain the
precise original model inputs. No projection S3 to C3 is assumed: the graph
coordinate has an arbitrary ambient group and uses its literal zpowers.
The matched realization must be the one constructed on this SAME generated
complement; this source supplies no additional cohomology or extension. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDTrialityToralOuterImageR44

variable {F Gamma G : Type*} [Group F] [Group Gamma] [Group G]

/-- Containing the whole graph factor forces each projected field element
back into the subgroup as its pure field element. -/
theorem subgroup_from_full_graph
    (A : Subgroup (F × Gamma)) (f : F) (g : Gamma)
    (hgraph : ∀ c ∈ Subgroup.zpowers g, (1,c) ∈ A)
    (hbound : ∀ x ∈ A, x.2 ∈ Subgroup.zpowers g)
    (hfield : A.map (MonoidHom.fst F Gamma)=Subgroup.zpowers f) :
    A=(Subgroup.zpowers f).prod (Subgroup.zpowers g) := by
  ext x
  constructor
  · intro hx
    refine ⟨?_,hbound x hx⟩
    rw [← hfield]
    exact ⟨x,hx,rfl⟩
  · rintro ⟨hxF,hxG⟩
    rw [← hfield] at hxF
    obtain ⟨y,hy,hyF⟩ := hxF
    change y.1=x.1 at hyF
    have hyG : (1,y.2⁻¹) ∈ A := hgraph _ ((Subgroup.zpowers g).inv_mem (hbound y hy))
    have hpure : (x.1,1) ∈ A := by
      have hm := A.mul_mem hy hyG
      simpa only [Prod.mul_def,mul_one,mul_inv_cancel,hyF] using hm
    have hm := A.mul_mem hpure (hgraph _ hxG)
    simpa only [Prod.mul_def,mul_one,one_mul] using hm

/-- The two pure-coordinate generators recover that exact subgroup image. -/
theorem original_generated_image
    (q : G →* F × Gamma) (sigma gamma : G) (f : F) (g : Gamma)
    (hsigma : q sigma=(f,1)) (hgamma : q gamma=(1,g))
    (A : Subgroup (F × Gamma))
    (hgraph : ∀ c ∈ Subgroup.zpowers g, (1,c) ∈ A)
    (hbound : ∀ x ∈ A, x.2 ∈ Subgroup.zpowers g)
    (hfield : A.map (MonoidHom.fst F Gamma)=Subgroup.zpowers f) :
    (Subgroup.zpowers sigma ⊔ Subgroup.zpowers gamma).map q=A := by
  rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,hsigma,hgamma]
  rw [subgroup_from_full_graph A f g hgraph hbound hfield]
  apply le_antisymm
  · apply sup_le
    · exact Subgroup.zpowers_le.mpr ⟨Subgroup.mem_zpowers f,(Subgroup.zpowers g).one_mem⟩
    · exact Subgroup.zpowers_le.mpr ⟨(Subgroup.zpowers f).one_mem,Subgroup.mem_zpowers g⟩
  · rintro x ⟨hxF,hxG⟩
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hxF
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hxG
    have hleft : ((f,1) : F × Gamma)^m ∈
        Subgroup.zpowers (f,1) ⊔ Subgroup.zpowers (1,g) :=
      (le_sup_left : Subgroup.zpowers (f,1) ≤
        Subgroup.zpowers (f,1) ⊔ Subgroup.zpowers (1,g))
        ((Subgroup.zpowers (f,1)).zpow_mem (Subgroup.mem_zpowers _) m)
    have hright : ((1,g) : F × Gamma)^n ∈
        Subgroup.zpowers (f,1) ⊔ Subgroup.zpowers (1,g) :=
      (le_sup_right : Subgroup.zpowers (1,g) ≤
        Subgroup.zpowers (f,1) ⊔ Subgroup.zpowers (1,g))
        ((Subgroup.zpowers (1,g)).zpow_mem (Subgroup.mem_zpowers _) n)
    have hmemb := (Subgroup.zpowers (f,1) ⊔ Subgroup.zpowers (1,g)).mul_mem hleft hright
    simpa only [Prod.pow_def,one_zpow,Prod.mul_def,mul_one,one_mul,hm,hn] using hmemb

variable {S : Type} [Group S]

/-- Original field/graph coordinates derive the exact outer-image input
of FullStabilizerR44 for the SAME ordinary character and generated B. -/
theorem actual_outer_image
    (chi : OrdinaryIrreducibleCharacter S)
    (coord : (MulAut S ⧸ innerAutomorphisms S) →* F × Gamma)
    (hcoord : Function.Injective coord)
    (sigma gamma : MulAut S) (f : F) (g : Gamma)
    (hsigma : coord (outerAutomorphismMap S sigma)=(f,1))
    (hgamma : coord (outerAutomorphismMap S gamma)=(1,g))
    (A : Subgroup (F × Gamma))
    (hA : A=chi.automorphismStabilizer.map (coord.comp (outerAutomorphismMap S)))
    (hgraph : ∀ c ∈ Subgroup.zpowers g, (1,c) ∈ A)
    (hbound : ∀ x ∈ A, x.2 ∈ Subgroup.zpowers g)
    (hfield : A.map (MonoidHom.fst F Gamma)=Subgroup.zpowers f) :
    (Subgroup.zpowers sigma ⊔ Subgroup.zpowers gamma).map (outerAutomorphismMap S)=
      chi.automorphismStabilizer.map (outerAutomorphismMap S) := by
  apply Subgroup.map_injective hcoord
  rw [Subgroup.map_map,Subgroup.map_map]
  exact (original_generated_image (coord.comp (outerAutomorphismMap S))
    sigma gamma f g hsigma hgamma A hgraph hbound hfield).trans hA

/-- Attach the actual coordinate classification to the matched pair already
constructed on the same original toral complement. -/
def fullRealization
    (chi : OrdinaryIrreducibleCharacter S)
    (coord : (MulAut S ⧸ innerAutomorphisms S) →* F × Gamma)
    (hcoord : Function.Injective coord)
    (sigma gamma : MulAut S) (f : F) (g : Gamma)
    (hsigma : coord (outerAutomorphismMap S sigma)=(f,1))
    (hgamma : coord (outerAutomorphismMap S gamma)=(1,g))
    (A : Subgroup (F × Gamma))
    (hA : A=chi.automorphismStabilizer.map (coord.comp (outerAutomorphismMap S)))
    (hgraph : ∀ c ∈ Subgroup.zpowers g, (1,c) ∈ A)
    (hbound : ∀ x ∈ A, x.2 ∈ Subgroup.zpowers g)
    (hfield : A.map (MonoidHom.fst F Gamma)=Subgroup.zpowers f)
    (P : CyclotomicMatchedPairRealization S chi
      (EvenDTrialityToralFullStabilizerR44.originalImage
        (Subgroup.zpowers sigma ⊔ Subgroup.zpowers gamma))) :
    CyclotomicMatchedPairRealization S chi chi.automorphismStabilizer :=
  EvenDTrialityToralFullStabilizerR44.fullRealization _ chi
    (actual_outer_image chi coord hcoord sigma gamma f g hsigma hgamma A hA hgraph hbound hfield) P

end Feit.EvenDTrialityToralOuterImageR44
