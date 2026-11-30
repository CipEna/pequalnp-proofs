import PEqualNP.Research.L_meta_8101.L_meta_8101_P21FamiliesFinalCompanion
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ElevenApplication
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Marker9X11K9P3Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X11K9P3Q4
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core coreMem)
attribute [local irreducible] core paired actual pureSigns countTypes mixed
def elevenNine:List Caps:=[⟨13,0,3,0⟩,⟨14,0,2,0⟩]
theorem nineElevenLastTwo {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=9)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):actual K f c∈elevenNine:=by
  have opt:=P21FamiliesFinalCompanion.prove9x11 ho pref tight c ha hb e
  rw [hk] at opt
  have eq:((pureSigns K f c).card,(pureSigns K f (!c)).card)=(3,4):=List.mem_singleton.mp opt
  have hp:(pureSigns K f c).card=3:=congrArg Prod.fst eq
  have hq:(pureSigns K f (!c)).card=4:=congrArg Prod.snd eq
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=0:=by omega
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤3:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤4:=geo.2 v vm
  have coarse {ls} (tab:Table ls 9 9 11 3 4 0 4 4 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 9 9 11 3 4 0 3 4) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 9 9 11 3 4 3 4) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  have base:=coarse T21A911K9P3Q4.checked
  have tt:=typeTotal K f c;rw [hm] at tt
  have zero:countTypes K f c=⟨0,0,0⟩:=by
    obtain ⟨x,y,z,h⟩:∃x y z,countTypes K f c=⟨x,y,z⟩:=by cases countTypes K f c;exact ⟨_,_,_,rfl⟩
    rw [h] at tt;change x+y+z=0 at tt;rw [h];congr 1 <;> omega
  have ty:(countTypes K f c,actual K f c)∈T21A911K9P3Q4.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d)):=List.mem_map.mpr ⟨_,base,by rw [zero]⟩
  have last:=marker P21Marker9X11K9P3Q4.checked ty
  have no:=P21ElevenApplication.excluded ho pref tight ha hb e
  have noD:actual K f c≠⟨12,0,4,0⟩:=by
    intro yes;apply no;unfold actualRow P21ElevenApplication.forbidden;rw [hk,hp,hq,zero,yes]
  exact (by decide +kernel : ∀w∈P21Marker9X11K9P3Q4.rest,w.2≠⟨12,0,4,0⟩ → w.2∈elevenNine) _ last noD
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.nineElevenLastTwo
