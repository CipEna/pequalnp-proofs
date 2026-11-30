import PEqualNP.Research.L_meta_8101.L_meta_8101_P21FamiliesTenOnly
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ExcludeSevenLow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Marker9X10K7P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X10K7P1Q2
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core coreMem)
attribute [local irreducible] core paired actual countTypes pureSigns mixed
theorem sevenNeedsTwo {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=7)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):2≤(pureSigns K f c).card:=by
  by_contra! low
  have opt:=P21FamiliesTenOnly.prove9x10 ho pref tight c ha hb e
  rw [hk] at opt
  have poss:∀x∈P21FamiliesTenOnly.KShape9X10K7.leftOver,x.1<2 → x=(1,2):=by decide +kernel
  have eq:=poss _ opt low
  have hp:(pureSigns K f c).card=1:=congrArg Prod.fst eq
  have hq:(pureSigns K f (!c)).card=2:=congrArg Prod.snd eq
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=2:=by omega
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤4:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤5:=geo.2 v vm
  have coarse {ls} (tab:Table ls 7 9 10 1 2 2 4 5 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 7 9 10 1 2 2 4 5) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 7 9 10 1 2 4 5) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  have b0:=coarse T21A910K7P1Q2.checked
  have ty:=typed P21Typed9X10K7P1Q2.checked b0
  have last:=marker P21Marker9X10K7P1Q2.checked ty
  have allowed:∀w∈P21Marker9X10K7P1Q2.rest,(7,1,2,w.1,w.2)∈P21ExcludeSevenLow.rows:=by decide +kernel
  apply applySignedRow ho pref tight ha hb (Or.inl ⟨rfl,rfl⟩) e P21ExcludeSevenLow.rows P21ExcludeSevenLow.excluded
  unfold actualRow;rw [hk,hp,hq];exact allowed _ last
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.sevenNeedsTwo
