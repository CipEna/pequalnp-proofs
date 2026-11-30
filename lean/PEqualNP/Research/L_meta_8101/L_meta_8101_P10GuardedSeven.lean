import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Tickets
namespace Cached8101.Cross.LinearBudget
open SixCore (core taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 900000
def guard (k p m z lost : Nat) :=
  let t:=k-lost; let j:=p+m
  4*t≤z+6*p ∨ 4*t+2≤z+4*j+2*p ∨ (2*t+2≤z+2*j ∧ 4*t+6≤z+6*j)

theorem actualGuard (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) :
    guard (paired f).card (pureSigns K f c).card (mixed K f c).card
      (edges (tagged f c) (tagged f (!c))) (edges (tagged f c) (fringe K f (!c))) := by
  let Z:=unpairedVertices K f c; let T:=guarded f c Z
  have sub : T⊆tagged f c:=Finset.sdiff_subset
  have cut:=twoLabelVisitors K ho pref c T sub (fun _ pt _ ym => guardMiss pt _ ym)
  have loss:=guardLoss (f:=f) (c:=c) Z
  change (tagged f c).card≤T.card+edges (tagged f c) (fringe K f (!c)) at loss
  rw [taggedCount ho] at loss
  have count:=Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=c))
  change (mixed K f c).card+(pureSigns K f c).card=(freeFor K f c).card at count
  have lim : (clearLabels K f c).card≤(freeFor K f c).card:=Finset.card_le_card
    ((Finset.filter_subset _ _ : clearLabels K f c⊆liveLabels K f c).trans (Finset.filter_subset _ _))
  have ez:=edgesMono sub (Finset.Subset.refl (tagged f (!c)))
  dsimp only at cut; unfold guard; omega

inductive Kind where | left | right | both
def present (kind : Kind) (u v : Nat) : Prop := match kind with
  | .left => v=0 | .right => u=0 | .both => 0<u ∧ 0<v
def bonusOK (kind : Kind) (W G : Weights) (m : Nat) : Prop := match kind with
  | .left => W.solo≤m | .right => G.solo≤m | .both => W.both+G.both≤m
theorem bonusFor {kind : Kind} {W G : Weights} {m u v : Nat}
    (ok : bonusOK kind W G m) (present' : present kind u v) : bonus W u v+bonus G v u≤m := by
  cases kind <;> simp only [present,bonusOK] at ok present' <;> unfold bonus <;> split_ifs <;> omega

def SevenTicket (kind : Kind) (lo hi : Nat) : Prop :=
  ∃W G : Weights, ∃m : Nat,Rules W 7 9 2 ∧ Rules G 7 10 3 ∧ bonusOK kind W G m ∧
    ∀z x y w : Nat,lo≤z → z≤hi → z+x+y+w=13 → y+w≤2*3 → x+w≤3*2 →
      guard 7 2 1 z x → guard 7 2 1 z y →
      need W 7 9 2+need G 7 10 3≤pay W z x y w 2 3+pay G z y x w 2 2+1*m → False

theorem sevenReject (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c) {kind lo hi} (tk : SevenTicket kind lo hi)
    (hk : (paired f).card=7) (ha : (core K.A K.B c).card=9) (hb : (core K.A K.B (!c)).card=10)
    (hp : (pureSigns K f c).card=2) (hq : (pureSigns K f (!c)).card=2) (hm : (mixed K f c).card=1)
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤2)
    (cap' : ∀y∈core K.A K.B c,degree (core K.A K.B (!c)) y≤3)
    (zl : lo≤edges (tagged f c) (tagged f (!c))) (zh : edges (tagged f c) (tagged f (!c))≤hi)
    (edge : edges (core K.A K.B c) (core K.A K.B (!c))=13)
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
#print axioms Cached8101.Cross.LinearBudget.sevenReject
