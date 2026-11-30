import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Join
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Transport
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Five
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14WindowCost
namespace Cached8101.Cross.Hall
open SixCore (core coreMem taggedInCore)
open BlockBudget
attribute [local irreducible] core near vertices pureSigns tagged pre fringe edges cross
set_option maxHeartbeats 400000
theorem stateWindow {K f S D} (C:State K f S true 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B true) (core K.A K.B false)=15):∃k,Window (oriented k false):=by
  classical
  have a:=C.leftSize;have b:=C.rightSize;have ho:=C.owns;have pref:=C.prefers
  have mem:=sevenFive C e
  have h:0<D.w ∧ 6≤D.z:=of_decide_eq_true (List.all_eq_true.mp
    (show fiveLeft.all (fun d=>decide (0<d.w ∧ 6≤d.z))=true by decide) _ mem)
  obtain ⟨i,one⟩:=Finset.card_eq_one.mp C.mixedSize
  have otherone:mixed K f false={i}:=(mixed_swap K f true).trans one
  let A:=core K.A K.B true
  let B:=core K.A K.B false
  have rev:edges B A=15:=(symmetric B A).trans e
  have live {d:Bool} {F} (Q:State K f S d 7 10 10 2 2 1 F)
      (ed:edges (core K.A K.B d) (core K.A K.B (!d))=15) (sing:mixed K f d={i}):
      (tagged f d∩vertices K.A K.B i).Nonempty:=by
    obtain ⟨j,jm⟩:=Finset.card_pos.mp (liveSeven Q ed)
    obtain ⟨mix,hm⟩:=Finset.mem_filter.mp jm
    obtain rfl:=Finset.mem_singleton.mp (sing ▸ mix)
    exact Finset.card_pos.mp hm
  obtain ⟨k,⟨Q⟩⟩:=Plane21.getSquareIndex (c:=true) (A:=A) (B:=B)
    (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) a b e
  let Vw:View A B (oriented k false):=⟨Q.point,Q.line,Q.pInj,Q.lInj,Q.points,Q.lines,Q.inc⟩
  have l:=preMixedLive (d:=true) (v:=Vw.p) ho pref Vw.pi Vw.points (live (d:=true) C e one)
  have r:=preMixedLive (d:=false) (v:=Vw.l) ho pref Vw.li Vw.lines (live (d:=false) C.flip rev otherone)
  have crossEq:cross (oriented k false) (Finset.univ\pre Vw.p (fringe K f true)) (Finset.univ\pre Vw.l (fringe K f false))=D.z:=
    (windowCost (c:=true) ho pref Vw).trans (congrArg Caps.z C.allocation)
  exact ⟨k,pre Vw.p (fringe K f true),pre Vw.l (fringe K f false),
    pre Vw.p (tagged f true∩vertices K.A K.B i),pre Vw.l (tagged f false∩vertices K.A K.B i),
    preFringeSize (d:=true) ho pref C.shared Vw.pi Vw.points a,preFringeSize (d:=false) ho pref C.shared Vw.li Vw.lines b,l,r,
    preMixedSub (K:=K) (f:=f) (i:=i) (d:=true) Vw.points,preMixedSub (K:=K) (f:=f) (i:=i) (d:=false) Vw.lines,(h.2.trans_eq crossEq.symm),
    sideRules (c:=true) C h.1 e Vw one r,sideRules (c:=false) C.flip h.1 rev Vw.flip otherone l⟩
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.stateWindow
