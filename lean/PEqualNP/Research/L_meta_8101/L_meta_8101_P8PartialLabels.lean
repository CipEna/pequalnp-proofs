import PEqualNP.Research.L_meta_8101.L_meta_8101_P8PartialBalance
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8TangentLabels
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 1500000
theorem oneHighNeedsTwo (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B (!c)).card=9) (deg : ∀y∈sameColor c,degree (core K.A K.B (!c)) y=1 ∨ degree (core K.A K.B (!c)) y=3)
    (one : frequency (core K.A K.B (!c)) (core K.A K.B c) 3=1) : 2≤(pureSigns K f (!c)).card := by
  classical
  let A := core K.A K.B (!c)
  let B := core K.A K.B c
  change ∀y∈sameColor c,degree A y=1 ∨ degree A y=3 at deg
  change frequency A B 3=1 at one
  have positive : 0<(pureSigns K f (!c)).card := by
    obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<A.card by change A.card=9 at a; omega)
    obtain ⟨s,sm,_⟩ := corePureSign K ho pm
    exact Finset.card_pos.mpr ⟨s,sm⟩
  by_contra! few
  obtain ⟨fr⟩ := NineAxes.frameOfPure K ho (show (pureSigns K f (!c)).card=1 by omega)
  have maximum (y) (yc : color y=c) : degree A y≤3 := by have h := deg y (mem_sameColor.mpr yc); omega
  have sub : tagged f c⊆B.filter (fun y => degree A y=3) := by
    intro m mt
    have md := taggedInCore ho pref c mt
    have mc : color m=c := (coreMem.mp md).1
    obtain ⟨p,pc,pm,_⟩ := tagPartner ho mt
    have pt : p∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pm ▸ (Finset.mem_filter.mp mt).2⟩
    have lim := taggedLoad K ho pref fr pt mc pm.symm maximum
    change A.card≤1+degree A m+2*3 at lim
    have profile := deg m (mem_sameColor.mpr mc)
    exact Finset.mem_filter.mpr ⟨md,by change A.card=9 at a; omega⟩
  have total := Finset.card_le_card sub
  change (tagged f c).card≤frequency A B 3 at total
  have t := taggedCount ho c; have six := allAtLeastSix K ho pref
  omega
theorem partialTagBalance (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (z : V) (D : Tangents (core K.A K.B c) (insert z (core K.A K.B (!c))))
    (b : (core K.A K.B (!c)).card=9) (eight : (paired f).card≤8)
    (two : 2≤(pureSigns K f c).card) :
    (paired f).card=8 ∧ (freeFor K f (!c)).card=4 ∧ ((tagged f c).image D.t ∩ core K.A K.B (!c))⊆tagged f (!c) := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let P:=tagged f c
  let M:=tagged f (!c)
  let H:=P.image D.t ∩ B
  have pa : P⊆A:=taggedInCore ho pref _
  have mb : M⊆B:=taggedInCore ho pref _
  have hb : H⊆B:=Finset.inter_subset_right
  have full : (P.image D.t).card=(paired f).card := (Finset.card_image_of_injOn (D.inj.mono pa)).trans (taggedCount ho _)
  have sub : P.image D.t⊆insert z H := by
    intro y ym
    obtain ⟨x,xp,rfl⟩:=Finset.mem_image.mp ym
    rcases Finset.mem_insert.mp (D.inside _ (pa xp)) with eq|inside
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨ym,inside⟩)
  have hsize : (paired f).card≤H.card+1 := by
    rw [←full]
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le z H)
  obtain ⟨s,info,loc⟩:=allCoreLabel K ho pref (!c)
  simp only [Bool.not_not] at loc
  have clean {q} (qh : q∈H) : ∀u∈unpairedVertices K f (!c),q∉near u := by
    obtain ⟨x,xp,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp qh).1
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
    obtain ⟨z,zp,zq⟩:=Finset.mem_image.mp (Finset.mem_inter.mp qh).1
    have d : degree A q=1:=zq ▸ D.deg _ (pa zp)
    have qx:=loc p pm x xp eq q (hb qh) (clean qh) ss ne
    exact (D.uniq x (pa xp) q (Finset.mem_insert_of_mem (hb qh)) d (near_mem.mpr (near_mem.mp qx).symm)).symm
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
  have size : (M∪H).card≤9 := (Finset.card_le_card (Finset.union_subset mb hb)).trans b.le
  have part:=freePartition K f (!c)
  simp only [Bool.not_not] at part
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  change (paired f).card=8 ∧ (freeFor K f (!c)).card=4 ∧ H⊆M
  exact LabelBalance.nearRigid (T:=M) (H:=H) (J:=freeFor K f (!c)) s (taggedCount ho (!c)) hsize size (by omega) eight
    (fun _ h => (info _ (mb h)).1) (fun _ h => (info _ (hb h)).1) left right
end Cached8101.Cross
#print axioms Cached8101.Cross.partialTagBalance
