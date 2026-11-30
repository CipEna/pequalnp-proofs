import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenFamily6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenFamily7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenFamily8
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16RectangleFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15GlobalCrossings
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101SixOrMore
namespace Cached8101.Cross.BlockBudget.R16
open SixCore (core coreMem taggedInCore)
open P15Front (Entry)
attribute [local irreducible] core near vertices pureSigns paired countTypes actual mixed
set_option maxHeartbeats 1600000
def elevenList:List Entry:=[(7,2,3,⟨0,0,0⟩,⟨6,3,5,1⟩),(7,2,3,⟨0,0,0⟩,⟨7,2,4,2⟩),(7,2,3,⟨0,0,0⟩,⟨8,1,4,2⟩),(7,2,3,⟨0,0,0⟩,⟨9,1,3,2⟩),(8,2,3,⟨0,0,1⟩,⟨10,1,3,1⟩),(8,2,3,⟨0,0,1⟩,⟨11,1,2,1⟩),(8,2,3,⟨0,0,1⟩,⟨12,0,2,1⟩)]
theorem elevenAt (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    ((paired f).card,(pureSigns K f c).card,(pureSigns K f (!c)).card,countTypes K f c,actual K f c)∈elevenList:=by
  have geom:=elevenDegrees (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) a b e
  obtain ⟨col,row,_⟩:=geom
  have st:State K f S c (paired f).card 9 11 (pureSigns K f c).card (pureSigns K f (!c)).card (mixed K f c).card (actual K f c):=
    ⟨ho,pref,tight,rfl,a,b,rfl,rfl,rfl,rfl,fun v vm=>(col v vm).trans (by decide),fun v vm=>(row v vm).trans (by decide)⟩
  have bottom:=allAtLeastSix K ho pref
  have top:=Finset.card_le_card (taggedInCore ho pref c)
  rw [taggedCount ho,a] at top
  have below:(paired f).card≠9:=fun k=>by have q:=nineSharedFloor K ho pref tight c k a;omega
  rcases (show (paired f).card=6 ∨ (paired f).card=7 ∨ (paired f).card=8 by omega) with k|k|k
  · rw [k] at st
    exact (List.not_mem_nil (P16ElevenFamily6.checked st col row e)).elim
  · rw [k] at st ⊢
    have v:=P16ElevenFamily7.checked st col row e
    unfold P16ElevenFamily7.rows at v;split at v
    · rename_i eq;obtain ⟨p,q⟩:=eq;rw [p,q]
      exact (by decide +kernel : ∀u∈P16Marker9X11K7P2Q3.rest,(7,2,3,u.1,u.2)∈elevenList) _ v
    · exact (List.not_mem_nil v).elim
  · rw [k] at st ⊢
    have v:=P16ElevenFamily8.checked st col row e
    unfold P16ElevenFamily8.rows at v;split at v
    · rename_i eq;obtain ⟨p,q⟩:=eq;rw [p,q]
      exact (by decide +kernel : ∀u∈P16Marker9X11K8P2Q3.rest,(8,2,3,u.1,u.2)∈elevenList) _ v
    · exact (List.not_mem_nil v).elim
end Cached8101.Cross.BlockBudget.R16
#print axioms Cached8101.Cross.BlockBudget.R16.elevenAt
