import PEqualNP.Research.L_meta_8101.L_meta_8101_P13FringeCounts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13FringeSieve
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
attribute [local irreducible] near core pureSigns vertices
set_option maxHeartbeats 1800000
namespace Fringe
noncomputable def bin {T M U Y} (F:FringeView T M U Y):Bin:=⟨F.D.n F.low,F.D.a F.low,F.D.a F.high⟩
theorem binCost {T M U Y} (F:FringeView T M U Y) (k:T.card=6):(bin F).cost=F.D.wires.card:=by
  have sz:=F.profileCount.1
  have hi:F.D.n F.high=6-F.D.n F.low:=by omega
  rw [F.forcedCount,hi]
  rfl
theorem forces {T M U Y} (F:FringeView T M U Y) (G:FringeView M T Y U)
    (kt:T.card=6) (km:M.card=6) (D:Caps) (z:edges T M=D.z) (x:edges U M=D.x) (y:edges T Y=D.y)
    (w:edges U Y=D.w) (j:U.card=4) (l:Y.card=4) (wc:D.w<4)
    (acap:∀s,F.D.a s≤2) (bcap:∀s,G.D.a s≤2)
    (r:∀p∈T,degree M p≤3) (u:∀v∈U,degree M v≤3) (t:∀v∈M,degree T v≤3) (v:∀v∈Y,degree T v≤3):
    bin F∈bins ∧ bin G∈bins ∧ AdmitsPair D (bin F) (bin G):=by
  have us:=missedCost U Y
  have ys:=missedCost Y U
  rw [j,w] at us
  rw [l,symmetric Y U,w] at ys
  have up:=(Finset.card_pos.mp (by omega):(clearOf U Y).Nonempty)
  have yp:=(Finset.card_pos.mp (by omega):(clearOf Y U).Nonempty)
  have a:=F.profileCount
  have b:=G.profileCount
  have lc:=F.lowCap up u
  have mc:=G.lowCap yp v
  have wh:=F.highCap (cap:=r)
  have vh:=G.highCap (cap:=t)
  have wt:=F.D.le F.low
  have vt:=G.D.le G.low
  have whi:=F.D.le F.high
  have vhi:=G.D.le G.high
  have ee:=missedCost T Y
  have ff:=missedCost M U
  rw [kt,y] at ee
  rw [km,symmetric M U,x] at ff
  have inside {T' M' J} (G':Assigned T' M' J):G'.wires.card≤edges T' M':=by
    rw [←incidenceCount]
    exact Finset.card_le_card (fun p m=> by rcases p with ⟨p,l⟩;exact G'.wireEdge m)
  have fz:=inside F.D
  have gz:=inside G.D
  rw [z] at fz
  rw [symmetric M T,z] at gz
  have hc:=binCost F kt
  have gc:=binCost G km
  have left: (bin F).loc D.z D.y:=by
    change F.D.n F.low≤3 ∧ F.D.a F.low≤F.D.n F.low ∧ F.D.a F.high≤6-F.D.n F.low ∧
      6≤F.D.a F.low+F.D.a F.high+D.y ∧ (0<F.D.a F.high → 6-F.D.n F.low≤4) ∧ (bin F).cost≤D.z
    exact ⟨lc,wt,by omega,by omega,fun h=>by have bound:=wh h;omega,hc.le.trans fz⟩
  have right: (bin G).loc D.z D.x:=by
    change G.D.n G.low≤3 ∧ G.D.a G.low≤G.D.n G.low ∧ G.D.a G.high≤6-G.D.n G.low ∧
      6≤G.D.a G.low+G.D.a G.high+D.x ∧ (0<G.D.a G.high → 6-G.D.n G.low≤4) ∧ (bin G).cost≤D.z
    exact ⟨mc,vt,by omega,by omega,fun h=>by have bound:=vh h;omega,gc.le.trans gz⟩
  have sp:=F.spend up
  have tp:=G.spend yp
  rw [km,x,←b.2] at sp
  rw [kt,symmetric Y T,y,←a.2] at tp
  have mulF:=Nat.mul_le_mul_left (F.D.n F.low) (show 4-D.w-1≤(clearOf U Y).card-1 by omega)
  have mulG:=Nat.mul_le_mul_left (G.D.n G.low) (show 4-D.w-1≤(clearOf Y U).card-1 by omega)
  have mass:=F.doubleWire G up yp
  rw [←hc,←gc,z] at mass
  have extra:edges (F.D.clearGroup F.high) (G.D.clearGroup G.high)≤(bin F).sharedCap (bin G):=by
    unfold Bin.sharedCap
    split
    · rename_i eq;exact fourCycleCap eq.1 eq.2
    · exact edgeProduct _ _
  refine ⟨inBins _ (by change F.D.n F.low≤6;omega) (acap _) (acap _),inBins _ (by change G.D.n G.low≤6;omega) (bcap _) (bcap _),left,right,?_,?_,?_⟩
  · change F.D.n F.low*(4-D.w-1)+6≤D.x+(G.D.a G.low+G.D.a G.high)
    omega
  · change G.D.n G.low*(4-D.w-1)+6≤D.y+(F.D.a F.low+F.D.a F.high)
    omega
  · omega
end Fringe
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.Fringe.forces

