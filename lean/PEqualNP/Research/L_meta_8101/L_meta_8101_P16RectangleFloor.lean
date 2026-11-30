import PEqualNP.Research.L_meta_8101.L_meta_8101_P16SevenClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16RectangleClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15ReducedFront
namespace Cached8101.Cross.BlockBudget.R16
open SixCore (core)
open P15Front
attribute [local irreducible] core near vertices pureSigns tagged fringe paired countTypes actual mixed
set_option maxHeartbeats 1600000
def entries16:List Entry:=[(6,2,2,⟨0,0,0⟩,⟨6,3,3,3⟩),(6,2,2,⟨0,0,0⟩,⟨6,4,3,2⟩),(6,2,2,⟨0,0,0⟩,⟨6,4,4,1⟩),(6,2,2,⟨0,0,0⟩,⟨6,5,4,0⟩),(6,2,2,⟨0,0,0⟩,⟨7,4,4,0⟩),(7,2,2,⟨0,0,1⟩,⟨12,1,1,1⟩),(7,2,3,⟨0,0,0⟩,⟨10,0,3,2⟩)]
theorem located:∀q∈reduced 10,q∈entries16:=by decide +kernel
theorem rectangleFloor (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=10):
    16≤edges (core K.A K.B c) (core K.A K.B (!c)):=by
  by_contra! low
  have old:=(frontierFloors K ho pref tight c a).2 b
  have eq:edges (core K.A K.B c) (core K.A K.B (!c))=15:=by omega
  have C:=stateAtFront K ho pref tight a b (Or.inr rfl) eq
  have incl:=located _ (reducedFront K ho pref tight a b (Or.inr rfl) eq (by omega))
  have parts:=partsCount K ho c
  simp only [entries16,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at incl
  rcases incl with h|h|h|h|h|h|h
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=0:=by omega
    rw [hk,hp,hq,hm,hd] at C
    exact impossible0 C
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=0:=by omega
    rw [hk,hp,hq,hm,hd] at C
    exact impossible1 C
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=0:=by omega
    rw [hk,hp,hq,hm,hd] at C
    exact impossible2 C
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=0:=by omega
    rw [hk,hp,hq,hm,hd] at C
    exact impossible3 C eq
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=0:=by omega
    rw [hk,hp,hq,hm,hd] at C
    exact impossible4 C
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=1:=by omega
    rw [hk,hp,hq,hm,hd] at C
    exact sevenTwelveImpossible C ht
  · obtain ⟨hk,hp,hq,ht,hd⟩:=h
    have hm:(mixed K f c).card=0:=by omega
    rw [hk,hp,hq,hm,hd] at C
    exact impossible6 C
end Cached8101.Cross.BlockBudget.R16
#print axioms Cached8101.Cross.BlockBudget.R16.rectangleFloor
