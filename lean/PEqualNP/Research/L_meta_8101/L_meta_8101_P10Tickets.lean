import PEqualNP.Research.L_meta_8101.L_meta_8101_P10WeightedPair
namespace Cached8101.Cross.LinearBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
def Ticket (k a b p q mix d l zlo zhi e : Nat) : Prop :=
  ∃W G : Weights, ∃m : Nat,Rules W k a d ∧ Rules G k b l ∧ W.solo≤m ∧ G.solo≤m ∧ W.both+G.both≤m ∧
    ∀z x y w : Nat,zlo≤z → z≤zhi → z+x+y+w≤e → y+w≤d*(b-k) → x+w≤l*(a-k) →
      need W k a (a-k)+need G k b (b-k)≤pay W z x y w p (b-k)+pay G z y x w q (a-k)+mix*m → False

theorem reject (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c) {k a b p q mix d l zlo zhi e}
    (tk : Ticket k a b p q mix d l zlo zhi e)
    (hk : (paired f).card=k) (ha : (core K.A K.B c).card=a) (hb : (core K.A K.B (!c)).card=b)
    (hp : (pureSigns K f c).card=p) (hq : (pureSigns K f (!c)).card=q) (hm : (mixed K f c).card=mix)
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d)
    (cap' : ∀y∈core K.A K.B c,degree (core K.A K.B (!c)) y≤l)
    (zl : zlo≤edges (tagged f c) (tagged f (!c))) (zh : edges (tagged f c) (tagged f (!c))≤zhi)
    (bound : edges (core K.A K.B c) (core K.A K.B (!c))≤e) : False := by
  obtain ⟨W,G,m,r,s,wa,gb,ab,impossible⟩:=tk
  obtain ⟨x,y,w,whole,dx,dy,cost⟩:=pair K ho pref tight c W G cap cap' (by rwa [hk,ha]) (by rwa [hk,hb]) wa gb ab
  rw [ha,hb,hk,hp,hq,hm] at cost; rw [hk,hb] at dx; rw [hk,ha] at dy
  exact impossible _ x y w zl zh (whole.le.trans bound) dx dy cost
end Cached8101.Cross.LinearBudget
#print axioms Cached8101.Cross.LinearBudget.reject
