import PEqualNP.Research.L_meta_8101.L_meta_8101_P14StateWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP14Five
namespace Cached8101.Cross.Hall
open SixCore (core coreMem taggedInCore)
open BlockBudget
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1800000

theorem fromReal (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (a:(core K.A K.B true).card=10) (b:(core K.A K.B false).card=10)
    (e:edges (core K.A K.B true) (core K.A K.B false)=15):∃k,Window (oriented k false):=by
  classical
  obtain ⟨cnt,p,_,_,_⟩:=ExactP13SingleWindow.window K ho pref tight true a b e
  obtain ⟨pp,qq⟩:=p
  have parts:=partsCount K ho true
  obtain ⟨col,row⟩:=square15Degrees K true a b e
  let D:=actual K f true
  have C:State K f S true 7 10 10 2 2 1 D:=⟨ho,pref,tight,cnt,a,b,pp,qq,by omega,rfl,
    fun v vm=>(col v vm).trans (by decide),fun v vm=>(row v vm).trans (by decide)⟩
  exact stateWindow C e
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.fromReal
