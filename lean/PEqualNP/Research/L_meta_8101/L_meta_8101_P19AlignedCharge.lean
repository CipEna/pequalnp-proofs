import PEqualNP.Research.L_meta_8101.L_meta_8101_P19AlignedRoutes
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ForcedArcs
namespace Cached8101.Cross.Aligned19
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000

theorem fringePerGroup {K f c s} {R:ProfileRoute K f c} {F:FreeRoute K f c R}
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (agree:Agrees R F) (pure:s∈pureSigns K f c):
    R.n s*v K f c s+(F.t s-R.n s)*FreeRoute.b K f c s≤
    ∑p∈F.group s,degree (fringe K f c) (R.toPacking.mate p):=by
  classical
  let U:=F.group s;let P:=R.toPacking.group s
  let D:=fun p=>degree (fringe K f c) (R.toPacking.mate p)
  have sub:P⊆U:=primarySubset agree pure
  have first:P.card*v K f c s≤∑p∈P,D p:=by
    simpa using (Finset.sum_le_sum (s:=P) (fun p pm=>(R.perTag pm).2))
  have second:(U\P).card*FreeRoute.b K f c s≤∑p∈U\P,D p:=by
    have per (p) (pm:p∈U\P):FreeRoute.b K f c s≤D p:=by
      have pg:p∈F.group s:=(Finset.mem_sdiff.mp pm).1
      apply Finset.card_le_card;intro q qb
      have qu:q∈fringe K f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp qb).1).1
      have ne:q≠p:=fun e=>(Finset.mem_sdiff.mp qu).2 (e ▸ (Finset.mem_filter.mp pg).1)
      exact Finset.mem_filter.mpr ⟨qu,F.forces ho pref pg (Finset.mem_union_right _ qb) ne⟩
    simpa using Finset.sum_le_sum per
  rw [Finset.card_sdiff_of_subset sub] at second
  have total:=Finset.sum_sdiff sub (f:=D)
  change P.card*v K f c s+(U.card-P.card)*FreeRoute.b K f c s≤∑p∈U,D p
  omega

theorem fringeBill {K f c} {R:ProfileRoute K f c} {F:FreeRoute K f c R}
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) (agree:Agrees R F):
    (∑s∈pureSigns K f c,(R.n s*v K f c s+(F.t s-R.n s)*FreeRoute.b K f c s))
       ≤edges (fringe K f c) (tagged f (!c)):=by
  classical
  let Q:=fringe K f c
  let D:=fun p=>degree Q (R.toPacking.mate p)
  have pay: (∑s∈pureSigns K f c,(R.n s*v K f c s+(F.t s-R.n s)*FreeRoute.b K f c s))
      ≤∑s∈pureSigns K f c,∑p∈F.group s,D p:=Finset.sum_le_sum fun s sm=>fringePerGroup ho pref agree sm
  have part: (∑s∈pureSigns K f c,∑p∈F.group s,D p)≤∑s∈freeFor K f c,∑p∈F.group s,D p:=
    Finset.sum_le_sum_of_subset pureSubsetFree
  have map:(tagged f c:Set V).MapsTo F.label ↑(freeFor K f c):=F.labels
  have all:(∑s∈freeFor K f c,∑p∈F.group s,D p)≤edges Q (tagged f (!c)):=by
    unfold FreeRoute.group;rw [Finset.sum_fiberwise_of_maps_to map]
    dsimp only [D];rw [←Finset.sum_image R.toPacking.unique]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates)
  exact pay.trans (part.trans all)
end Cached8101.Cross.Aligned19
#print axioms Cached8101.Cross.Aligned19.fringeBill
