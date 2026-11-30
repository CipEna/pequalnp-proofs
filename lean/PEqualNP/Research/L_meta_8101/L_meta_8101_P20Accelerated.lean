import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SevenLookup
namespace Cached8101.Cross.BlockBudget.Owners20.Seven
open SqCert17 (Pr)
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000
def highest:Nat→Nat→Nat
| 0,e=>[7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7].getD e 7
| 1,e=>[7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7].getD e 7
| 2,e=>[1,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7].getD e 7
| 3,e=>[0,0,2,2,3,4,7,7,7,7,7,7,7,7,7,7,7].getD e 7
| 4,e=>[0,0,0,0,2,2,3,3,3,4,5,6,6,6,6,6,6].getD e 7
| 5,e=>[0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3].getD e 7
| 6,e=>[0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3].getD e 7
| 7,e=>[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0].getD e 7
| _,_=>7
theorem highestSound {n e h:Nat} (ns:n≤7) (es:e≤16) (hs:h≤7) (cost:expCost n h≤e):h≤highest n e:=
 (by decide +kernel : ∀n:Fin 8,∀e:Fin 17,∀h:Fin 8,expCost n h≤e → h.val≤highest n e)
 ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩ cost
def coarse (D:Caps) (r s m:Pr):Prop:=
  let H:=highest (7-(r.n+s.n+m.n)) (D.z-(en r.n r.h+en s.n s.h+en m.n m.h))
  56≤D.z+D.x+r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+m.h+H*(D.y+D.w) ∧
  42≤D.z+r.h*(7-r.h)+s.h*(7-s.h)+m.h+H*D.y ∧
  14≤D.x+r.h*(2-r.v)+s.h*(2-s.v)+m.h+H*D.w
instance (D r s m):Decidable (coarse D r s m):=by unfold coarse;infer_instance
theorem relax {D r s m vm H} (lim:D.z≤16) (cap:H≤7) (acc:accepts D r s m vm H):coarse D r s m:=by
  obtain ⟨cost,_,a,b,c⟩:=acc
  let E:=en r.n r.h+en s.n s.h+en m.n m.h
  let G:=highest (7-(r.n+s.n+m.n)) (D.z-E)
  have cash:expCost (7-(r.n+s.n+m.n)) H≤D.z-E:=by dsimp only [E];omega
  have inc:H≤G:=highestSound (Nat.sub_le ..) ((Nat.sub_le ..).trans lim) cap cash
  have fee (n):m.h*min 1 n≤m.h:=by simpa using Nat.mul_le_mul_left m.h (min_le_left 1 n)
  have p:=fee (9-m.h-vm);have q:=fee (7-m.h);have w:=fee (2-vm)
  have g1:=Nat.mul_le_mul_right (D.y+D.w) inc;have g2:=Nat.mul_le_mul_right D.y inc;have g3:=Nat.mul_le_mul_right D.w inc
  change _≤_+G*(D.y+D.w) ∧ _≤_+G*D.y ∧ _≤_+G*D.w;omega
def pairPass (D:Caps) (r s:Pr):Prop:=
  7≤r.h+s.h ∧ 2≤r.v+s.v ∧ r.n*r.v+s.n*s.v≤D.x ∧ r.n+s.n≤7 ∧ en r.n r.h+en s.n s.h≤D.z
instance (D r s):Decidable (pairPass D r s):=by unfold pairPass;infer_instance
def fast (D:Caps) (P M:List Pr) (ks:List Key):Prop:=
 ∀r∈P,∀s∈P,pairPass D r s → ∀m∈M,pre D r s m → coarse D r s m →
 ∀vm:Fin 3,∀H:Fin 8,accepts D r s m vm H → ∃q∈ks,shape q r s m vm H
instance (D P M ks):Decidable (fast D P M ks):=by unfold fast;infer_instance
theorem fastSound {D P M ks} (lim:D.z≤16) (pass:fast D P M ks):primaryTest D P M ks:=by
  intro r rm s sm m mm good v H acc
  obtain ⟨n,tag,fr,cost,hm,en⟩:=good
  exact pass _ rm _ sm ⟨tag,fr,cost,by omega,by omega⟩ _ mm
    ⟨n,tag,fr,cost,hm,en⟩ (relax lim (by omega) acc) v H acc
end Cached8101.Cross.BlockBudget.Owners20.Seven
#print axioms Cached8101.Cross.BlockBudget.Owners20.Seven.fastSound
