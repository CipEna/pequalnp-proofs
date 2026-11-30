import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenList
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenParity
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16JointLayers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TripleNo
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareCert0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareCert1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareCert6
namespace Cached8101.Cross.BlockBudget.R16
open SixCore (core coreMem taggedInCore)
open P15Front (Entry)
attribute [local irreducible] core near vertices pureSigns paired countTypes actual mixed
set_option maxHeartbeats 1600000
def threeCutResidual:List Entry:=[(7,2,3,⟨0,0,0⟩,⟨8,1,4,2⟩),(7,2,3,⟨0,0,0⟩,⟨9,1,3,2⟩),(8,2,3,⟨0,0,1⟩,⟨10,1,3,1⟩),(8,2,3,⟨0,0,1⟩,⟨12,0,2,1⟩)]
theorem threeCutAtEleven (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    ((paired f).card,(pureSigns K f c).card,(pureSigns K f (!c)).card,countTypes K f c,actual K f c)∈threeCutResidual:=by
  have h:=elevenAt K ho pref tight a b e
  obtain ⟨col,row,_⟩:=elevenDegrees (c:=c) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) a b e
  have st:State K f S c (paired f).card 9 11 (pureSigns K f c).card (pureSigns K f (!c)).card (mixed K f c).card (actual K f c):=
    ⟨ho,pref,tight,rfl,a,b,rfl,rfl,rfl,rfl,fun v vm=>(col v vm).trans (by decide),fun v vm=>(row v vm).trans (by decide)⟩
  have parts:=partsCount K ho c
  simp only [elevenList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=0:=by omega
    rw [hk,hp,hq,hm,hd] at st
    obtain ⟨r,s,l,live⟩:=Triple16.actualTriple st.flip (by simpa only [Bool.not_not] using row) (by simpa only [Bool.not_not] using col)
    exact (Triple16.impossible r s l live).elim
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=0:=by omega
    rw [hk,hp,hq,hm,hd] at st
    have bad:=Bare16.jointFloor st (by decide) col row Bare16.cert1 Bare16.cert0
    exact (False.elim ((by decide : ¬ (7+6≤7+4)) bad))
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h;rw [hk,hp,hq,ht,hd];decide
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h;rw [hk,hp,hq,ht,hd];decide
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h;rw [hk,hp,hq,ht,hd];decide
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=1:=by omega
    rw [hk,hp,hq,hm,hd] at st
    exact (Bare16.emptyRows st (by decide) col row Bare16.cert6).elim
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h;rw [hk,hp,hq,ht,hd];decide
end Cached8101.Cross.BlockBudget.R16
#print axioms Cached8101.Cross.BlockBudget.R16.threeCutAtEleven
