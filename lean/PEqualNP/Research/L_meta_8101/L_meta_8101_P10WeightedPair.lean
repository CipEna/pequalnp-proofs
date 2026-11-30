import PEqualNP.Research.L_meta_8101.L_meta_8101_P10WeightedShore
namespace Cached8101.Cross.LinearBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 900000

def need (W : Weights) (k a u : Nat) := W.assign*k+W.pure*k+W.fringe*u+W.demand*(k*(a-1))
def pay (W : Weights) (z x y w p o : Nat) := W.energy*z+W.outer*x+W.omitted*(y+w)+W.demand*(z+x)+p*W.pureCap+o*W.extraCap

theorem pairWith (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) (W G : Weights) {d l m}
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d)
    (cap' : ∀y∈core K.A K.B c,degree (core K.A K.B (!c)) y≤l)
    (r : Rules W (paired f).card (core K.A K.B c).card d) (s : Rules G (paired f).card (core K.A K.B (!c)).card l)
    (permission : ∀i∈mixed K f c,bonus W (h K f c i) (h K f (!c) i)+bonus G (h K f (!c) i) (h K f c i)≤m) :
    let a:=(core K.A K.B c).card; let b:=(core K.A K.B (!c)).card; let k:=(paired f).card
    let u:=a-k; let v:=b-k; let z:=edges (tagged f c) (tagged f (!c))
    ∃x y w : Nat,z+x+y+w=edges (core K.A K.B c) (core K.A K.B (!c)) ∧
      y+w≤d*v ∧ x+w≤l*u ∧ x=edges (fringe K f c) (tagged f (!c)) ∧ y=edges (tagged f c) (fringe K f (!c)) ∧
        need W k a u+need G k b v≤pay W z x y w (pureSigns K f c).card v+
          pay G z y x w (pureSigns K f (!c)).card u+(mixed K f c).card*m := by
  classical
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  let T:=tagged f c; let M:=tagged f (!c); let U:=fringe K f c; let Vv:=fringe K f (!c)
  let k:=(paired f).card; let z:=edges T M; let x:=edges U M; let y:=edges T Vv; let w:=edges U Vv
  have subT:=taggedInCore ho pref c; have subM:=taggedInCore ho pref (!c)
  have af : edges A Vv=w+y:=(splitShore subT Vv).symm
  have bf : edges B U=w+x:=by change edges B U=edges U Vv+edges U M; rw [symmetric U Vv,symmetric U M]; exact (splitShore subM U).symm
  have whole : z+x+y+w=edges A B:=by
    have m1 : w+y=edges A Vv:=af.symm
    have m2 : x+z=edges A M:=splitShore subT M
    have m3 : edges A Vv+edges A M=edges A B:=Finset.sum_sdiff (f:=degree A) subM
    omega
  have cnt (s) : (fringe K f s).card=(core K.A K.B s).card-k:=by
    unfold fringe; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref s),taggedCount ho]
  have cntU : U.card=A.card-k:=cnt c; have cntV : Vv.card=B.card-k:=cnt (!c)
  have va:=Finset.sum_le_sum (s:=Vv) (fun q qm => cap q (Finset.mem_sdiff.mp qm).1)
  have vb:=Finset.sum_le_sum (s:=U) (fun q qm => cap' q (Finset.mem_sdiff.mp qm).1)
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm Vv.card,cntV] at va
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm U.card,cntU] at vb
  change edges A Vv≤_ at va; change edges B U≤_ at vb
  rw [af] at va; rw [bf] at vb
  rw [Nat.add_comm w y] at va; rw [Nat.add_comm w x] at vb
  refine ⟨x,y,w,whole,va,vb,rfl,rfl,?_⟩
  have left:=shore K ho pref tight c W cap r
  have right:=shore K ho pref tight (!c) G (by simpa only [Bool.not_not] using cap') s
  dsimp only at left right; simp only [Bool.not_not] at right
  rw [mixed_swap,symmetric (tagged f (!c)) (tagged f c),symmetric (fringe K f (!c)) (tagged f c)] at right
  let J:=mixed K f c
  have cut:=Finset.sum_le_sum permission
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cut
  change (∑i∈J,bonus W (h K f c i) (h K f (!c) i))+(∑i∈J,bonus G (h K f (!c) i) (h K f c i))≤J.card*m at cut
  change need W k A.card U.card≤W.energy*z+W.outer*x+W.omitted*(edges A Vv)+W.demand*(z+x)+
      (pureSigns K f c).card*W.pureCap+Vv.card*W.extraCap+∑s∈J,bonus W (h K f c s) (h K f (!c) s) at left
  change need G k B.card Vv.card≤G.energy*z+G.outer*y+G.omitted*(edges B U)+G.demand*(z+y)+
      (pureSigns K f (!c)).card*G.pureCap+U.card*G.extraCap+∑s∈J,bonus G (h K f (!c) s) (h K f c s) at right
  rw [af,Nat.add_comm w y,cntU,cntV] at left
  rw [bf,Nat.add_comm w x,cntV,cntU] at right
  change need W k A.card (A.card-k)+need G k B.card (B.card-k)≤pay W z x y w (pureSigns K f c).card (B.card-k)+pay G z y x w (pureSigns K f (!c)).card (A.card-k)+J.card*m
  unfold pay; omega
theorem pair (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) (W G : Weights) {d l m}
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d)
    (cap' : ∀y∈core K.A K.B c,degree (core K.A K.B (!c)) y≤l)
    (r : Rules W (paired f).card (core K.A K.B c).card d) (s : Rules G (paired f).card (core K.A K.B (!c)).card l)
    (ma : W.solo≤m) (mb : G.solo≤m) (ab : W.both+G.both≤m) :
    let a:=(core K.A K.B c).card; let b:=(core K.A K.B (!c)).card; let k:=(paired f).card
    let u:=a-k; let v:=b-k; let z:=edges (tagged f c) (tagged f (!c))
    ∃x y w : Nat,z+x+y+w=edges (core K.A K.B c) (core K.A K.B (!c)) ∧
      y+w≤d*v ∧ x+w≤l*u ∧
        need W k a u+need G k b v≤pay W z x y w (pureSigns K f c).card v+
          pay G z y x w (pureSigns K f (!c)).card u+(mixed K f c).card*m := by
  obtain ⟨x,y,w,e,dx,dy,_,_,cost⟩:=pairWith K ho pref tight c W G (m:=m) cap cap' r s (by
    intro i _; unfold bonus; split_ifs <;> omega)
  exact ⟨x,y,w,e,dx,dy,cost⟩
end Cached8101.Cross.LinearBudget
#print axioms Cached8101.Cross.LinearBudget.pair
