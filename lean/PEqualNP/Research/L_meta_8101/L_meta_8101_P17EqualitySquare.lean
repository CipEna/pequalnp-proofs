import PEqualNP.Research.L_meta_8101.L_meta_8101_P17ElevenCut
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16FrozenEleven
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16RectangleFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15GlobalCrossings
namespace Cached8101.Cross.BlockBudget.Cert17
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns paired countTypes actual mixed edges
set_option maxHeartbeats 1400000
/-- Fifteen crossings are impossible if the shores have nine and eleven vertices. -/
theorem elevenFloor (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=11):
    16≤edges (core K.A K.B c) (core K.A K.B (!c)):=by
  have floor:=(P15Front.globalCrossings K ho pref tight c).1
  by_contra! less
  have eq:edges (core K.A K.B c) (core K.A K.B (!c))=15:=by omega
  have loc:=R16.remainingEleven K ho pref tight a b eq
  simp only [R16.selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at loc
  obtain ⟨hk,hp,hq,ty,hd⟩:=loc
  have parts:=partsCount K ho c
  have hm:(mixed K f c).card=1:=by omega
  have geom:=elevenDegrees (c:=c) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1)
    (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) a b eq
  have C:State K f S c 8 9 11 2 3 1 D:=
    ⟨ho,pref,tight,hk,a,b,hp,hq,hm,hd,fun v vm=>(geom.1 v vm).trans (by decide),fun v vm=>(geom.2.1 v vm).trans (by decide)⟩
  exact elevenLastImpossible C ty eq

/-- Equality in the checked global crossing bound forces both cores to have size nine. -/
theorem equalitySquare (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    (core K.A K.B c).card=9 ∧ (core K.A K.B (!c)).card=9:=by
  have right (t:Bool) (a:(core K.A K.B t).card=9) (u:(core K.A K.B (!t)).card≤11)
      (eq:edges (core K.A K.B t) (core K.A K.B (!t))=15):(core K.A K.B (!t)).card=9:=by
    have lb:=coreNineFloor K ho pref tight (!t)
    by_contra no
    have pick:(core K.A K.B (!t)).card=10 ∨ (core K.A K.B (!t)).card=11:=by omega
    rcases pick with b|b
    · have h:=R16.rectangleFloor K ho pref tight a b;omega
    · have h:=elevenFloor K ho pref tight a b;omega
  rcases (P15Front.globalCrossings K ho pref tight c).2 e with ⟨a,b⟩|⟨b,a⟩
  · exact ⟨a,right c a b e⟩
  · have e':edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by rw [Bool.not_not,symmetric];exact e
    exact ⟨by simpa only [Bool.not_not] using right (!c) b (by simpa only [Bool.not_not] using a) e',b⟩
end Cached8101.Cross.BlockBudget.Cert17
#print axioms Cached8101.Cross.BlockBudget.Cert17.equalitySquare
