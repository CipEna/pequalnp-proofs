import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Balance
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8AllCore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Tangents
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 650000
/-- For a tangent matching, the clean tangents of tagged points and
the tagged lines must occupy the same four labels and coincide as sets. -/
theorem tangentTagBalance (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (D : Tangents (core K.A K.B c) (core K.A K.B (!c)))
    (b : (core K.A K.B (!c)).card=10) (eight : (paired f).card≤8)
    (two : 2≤(pureSigns K f c).card) :
    (paired f).card=8 ∧ (freeFor K f (!c)).card=4 ∧ tagged f (!c)=(tagged f c).image D.t := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let P:=tagged f c
  let M:=tagged f (!c)
  let H:=P.image D.t
  have pa : P⊆A:=taggedInCore ho pref _
  have mb : M⊆B:=taggedInCore ho pref _
  have hb : H⊆B:=Finset.image_subset_iff.mpr (fun _ pm => D.inside _ (pa pm))
  have hsize : H.card=(paired f).card := (Finset.card_image_of_injOn (D.inj.mono pa)).trans (taggedCount ho _)
  obtain ⟨s,info,loc⟩:=allCoreLabel K ho pref (!c)
  simp only [Bool.not_not] at loc
  have clean {q} (qh : q∈H) : ∀u∈unpairedVertices K f (!c),q∉near u := by
    obtain ⟨x,xp,rfl⟩:=Finset.mem_image.mp qh
    intro u um qu
    have u0 : u∈A \ P:=by simpa only [unpairedVertices,Bool.not_not] using um
    have d : (A.filter fun z => z∈near (D.t x)).card=1:=D.deg _ (pa xp)
    have eq:=Finset.card_le_one.mp d.le _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp u0).1,near_mem.mpr (near_mem.mp qu).symm⟩) _
      (Finset.mem_filter.mpr ⟨pa xp,D.inc x (pa xp)⟩)
    exact (Finset.mem_sdiff.mp u0).2 (eq ▸ xp)
  have mate {p} (pm : p∈M) : ∃x∈P,f x=f p := by
    obtain ⟨x,xc,eq,_⟩:=tagPartner ho pm
    exact ⟨x,Finset.mem_filter.mpr ⟨mem_sameColor.mpr (by simpa only [Bool.not_not] using xc),eq ▸ (Finset.mem_filter.mp pm).2⟩,eq⟩
  have rule {p x q} (pm : p∈M) (xp : x∈P) (eq : f x=f p) (qh : q∈H) (ss : s p=s q) (ne : q≠p) :
      q=D.t x := by
    obtain ⟨z,zp,zq⟩:=Finset.mem_image.mp qh
    have d : degree A q=1:=zq ▸ D.deg _ (pa zp)
    have qx:=loc p pm x xp eq q (hb qh) (clean qh) ss ne
    exact (D.uniq x (pa xp) q (hb qh) d (near_mem.mpr (near_mem.mp qx).symm)).symm
  have left (p) (pm : p∈M) : ((LabelBalance.fiber H s (s p)).erase p).card≤1 := by
    obtain ⟨x,xp,eq⟩:=mate pm
    have sub : (LabelBalance.fiber H s (s p)).erase p⊆{D.t x} := by
      intro q qm
      obtain ⟨ne,qf⟩:=Finset.mem_erase.mp qm
      obtain ⟨qh,ss⟩:=Finset.mem_filter.mp qf
      exact Finset.mem_singleton.mpr (rule pm xp eq qh ss.symm ne)
    exact (Finset.card_le_card sub).trans (by simp)
  have right (q) (qh : q∈H) : ((LabelBalance.fiber M s (s q)).erase q).card≤1 := by
    apply Finset.card_le_one.mpr
    intro p pm r rm
    obtain ⟨pq,pf⟩:=Finset.mem_erase.mp pm
    obtain ⟨rq,rf⟩:=Finset.mem_erase.mp rm
    obtain ⟨pt,sp⟩:=Finset.mem_filter.mp pf
    obtain ⟨rt,sr⟩:=Finset.mem_filter.mp rf
    obtain ⟨x,xp,eq⟩:=mate pt
    obtain ⟨y,yp,eq'⟩:=mate rt
    have same:=D.inj (pa xp) (pa yp) ((rule pt xp eq qh sp pq.symm).symm.trans (rule rt yp eq' qh sr rq.symm))
    exact sameOwnerInjective ho ((coreMem.mp (mb pt)).1.trans (coreMem.mp (mb rt)).1.symm) (eq.symm.trans ((congrArg f same).trans eq'))
  have size : (M∪H).card≤10 := (Finset.card_le_card (Finset.union_subset mb hb)).trans b.le
  have part:=freePartition K f (!c)
  simp only [Bool.not_not] at part
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  exact LabelBalance.rigid s (taggedCount ho _) hsize size (by omega) eight
    (fun _ h => (info _ (mb h)).1) (fun _ h => (info _ (hb h)).1) left right
end Cached8101.Cross
#print axioms Cached8101.Cross.tangentTagBalance
