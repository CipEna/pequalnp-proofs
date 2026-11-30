import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Wire
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13PureCuts
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near pureSigns vertices
set_option maxHeartbeats 1300000
structure FringeView (T M U Y:Finset V) where
  J:Finset (OperandId 20)
  D:Assigned T M J
  low:OperandId 20
  high:OperandId 20
  ne:low≠high
  pair:J={low,high}
  clear:D.C=clearOf T Y
  hits:∀p∈D.group low,∀u∈clearOf U Y,u∈near (D.mate p)
namespace BlockBudget
theorem getFringeView {K f S c d k a b q} (C:State K f S c k a b 2 q 0 d)
    (pos:d.x<k): Nonempty (FringeView (tagged f c) (tagged f (!c)) (fringe K f c) (fringe K f (!c))):=by
  classical
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c
  obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  let G:=freeAssigned F C.owns C.prefers
  have take (p) (pt:p∈tagged f c):G.lab p∈pureSigns K f c:=by
    by_contra no
    have m:G.lab p∈mixed K f c:=Finset.mem_sdiff.mpr ⟨G.inside p pt,no⟩
    exact (Finset.card_pos.mpr ⟨_,m⟩).ne' C.mixedSize
  let W:=Assigned.shrinkPalette G take
  have gap:=missedCost (tagged f (!c)) (fringe K f c)
  rw [symmetric (tagged f (!c)) (fringe K f c),taggedCount C.owns,C.shared] at gap
  change k≤(clearOf (tagged f (!c)) (fringe K f c)).card+(actual K f c).x at gap
  rw [C.allocation] at gap
  obtain ⟨l,lc⟩:=Finset.card_pos.mp (show 0<(clearOf (tagged f (!c)) (fringe K f c)).card by omega)
  have lm:l∈tagged f (!c):=(Finset.mem_sdiff.mp lc).1
  obtain ⟨v,vt,vl⟩:=Finset.mem_image.mp (W.onto.ge lm)
  let h:=W.lab v
  have hp:h∈pureSigns K f c:=take v vt
  have ec:=Finset.card_erase_add_one hp
  obtain ⟨s,es⟩:=Finset.card_eq_one.mp (show ((pureSigns K f c).erase h).card=1 by rw [C.pure] at ec;omega)
  have eq:(pureSigns K f c)={s,h}:=by rw [←Finset.insert_erase hp,es,Finset.pair_comm]
  have sh:s≠h:= (Finset.mem_erase.mp (es.ge (Finset.mem_singleton_self s))).1
  have localize {p u} (pt:p∈tagged f c) (uc:u∈clearOf (fringe K f c) (fringe K f (!c))) (hold:u∈vertices K.A K.B (W.lab p)):
      u∈near (W.mate p):=by
    exact F.clear p pt u (FreeRoute.clearSub Finset.sdiff_subset uc) hold (fun eq=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp uc).1).2 (eq ▸ pt))
  refine ⟨⟨_,W,s,h,sh,eq,rfl,?_⟩⟩
  intro p pg u uc
  obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
  obtain ⟨t,tm,_,hold⟩:=corePureSign K C.owns (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp uc).1).1
  have oth:t≠h:=by
    rintro rfl
    have edge:=localize vt uc (Finset.mem_inter.mp hold).1
    rw [vl] at edge
    exact (Finset.mem_sdiff.mp lc).2 (Finset.mem_biUnion.mpr ⟨u,(Finset.mem_sdiff.mp uc).1,near_mem.mpr (near_mem.mp edge).symm⟩)
  rw [eq] at tm
  have ts:t=s:=((Finset.mem_insert.mp tm).resolve_right (fun m=>oth (Finset.mem_singleton.mp m)))
  apply localize pt uc
  rw [show W.lab p=s from ps,←ts]
  exact (Finset.mem_inter.mp hold).1
end BlockBudget
namespace FringeView
variable {T M U Y} (F:FringeView T M U Y)
theorem dirtyMate (pos:(clearOf U Y).Nonempty) (p) (pt:p∈T) (ps:F.D.lab p=F.low): F.D.mate p∉clearOf M U:=by
  rintro clean
  obtain ⟨u,um⟩:=pos
  have edge:=F.hits p (Finset.mem_filter.mpr ⟨pt,ps⟩) u um
  exact (Finset.mem_sdiff.mp clean).2 (Finset.mem_biUnion.mpr ⟨u,(Finset.mem_sdiff.mp um).1,near_mem.mpr (near_mem.mp edge).symm⟩)
theorem rest : F.D.restClear F.low=F.D.clearGroup F.high:=by
  ext p
  simp only [Assigned.restClear,Assigned.clearGroup,Finset.mem_filter]
  refine and_congr_right fun pc=>?_
  have m:=F.pair.le (F.D.inside p (F.D.clean pc))
  rw [Finset.mem_insert,Finset.mem_singleton] at m
  exact ⟨fun h=>m.resolve_left h,fun h eq=>F.ne (eq.symm.trans h)⟩
theorem sumPair (g:OperandId 20→Nat):(∑i∈F.J,g i)=g F.low+g F.high:=by rw [F.pair,Finset.sum_pair F.ne]
theorem forcedCount : F.D.wires.card=Assigned.mass (F.D.n F.low) (F.D.a F.low)+Assigned.mass (F.D.n F.high) (F.D.a F.high):=by
  exact F.D.wireMass.trans (F.sumPair _)
theorem profileCount : F.D.n F.low+F.D.n F.high=T.card ∧ F.D.a F.low+F.D.a F.high=(clearOf T Y).card:=by
  have h:=F.D.counts
  rw [F.sumPair,F.sumPair,F.clear] at h
  exact h
end FringeView
end Cached8101.Cross
#print axioms Cached8101.Cross.BlockBudget.getFringeView

