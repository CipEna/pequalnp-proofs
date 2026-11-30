import PEqualNP.Research.L_meta_8101.L_meta_8101_P10GuardedSeven
namespace Cached8101.Cross.LinearBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core near vertices pureSigns
def SevenSquareTicket (kind : Kind) (lo hi : Nat) : Prop :=
  ∃W G : Weights, ∃m : Nat,Rules W 7 9 4 ∧ Rules G 7 9 4 ∧ bonusOK kind W G m ∧
    ∀z x y w : Nat,lo≤z → z≤hi → z+x+y+w=12 → y+w≤4*2 → x+w≤4*2 →
      guard 7 2 1 z x → guard 7 2 1 z y →
      need W 7 9 2+need G 7 9 2≤pay W z x y w 2 2+pay G z y x w 2 2+1*m → False

theorem sevenSquareReject (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c) {kind lo hi} (tk : SevenSquareTicket kind lo hi)
    (hk : (paired f).card=7) (ha : (core K.A K.B c).card=9) (hb : (core K.A K.B (!c)).card=9)
    (hp : (pureSigns K f c).card=2) (hq : (pureSigns K f (!c)).card=2) (hm : (mixed K f c).card=1)
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤4)
    (cap' : ∀y∈core K.A K.B c,degree (core K.A K.B (!c)) y≤4)
    (zl : lo≤edges (tagged f c) (tagged f (!c))) (zh : edges (tagged f c) (tagged f (!c))≤hi)
    (edge : edges (core K.A K.B c) (core K.A K.B (!c))=12)
    (mode : ∀i∈mixed K f c,present kind (h K f c i) (h K f (!c) i)) : False := by
  obtain ⟨W,G,m,r,s,ok,no⟩:=tk
  obtain ⟨x,y,w,whole,dx,dy,ex,ey,cost⟩:=pairWith K ho pref tight c W G (m:=m) cap cap'
    (by rwa [hk,ha]) (by rwa [hk,hb]) (fun i im => bonusFor ok (mode i im))
  rw [edge] at whole
  have g:=actualGuard K ho pref c; rw [hk,hp,hm,←ey] at g
  have g':=actualGuard K ho pref (!c)
  simp only [Bool.not_not,mixed_swap] at g'
  rw [hk,hq,hm,symmetric (tagged f (!c)) (tagged f c),symmetric (tagged f (!c)) (fringe K f c),←ex] at g'
  rw [hk,ha,hb,hp,hq,hm] at cost; rw [hk,hb] at dx; rw [hk,ha] at dy
  exact no _ x y w zl zh whole dx dy g' g cost
end Cached8101.Cross.LinearBudget
#print axioms Cached8101.Cross.LinearBudget.sevenSquareReject
