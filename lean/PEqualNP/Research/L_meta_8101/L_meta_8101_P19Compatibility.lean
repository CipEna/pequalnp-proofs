import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Links
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Fast
namespace Cached8101.Cross.BlockBudget.Owner19

structure Triple where
  a:Nat
  b:Nat
  c:Nat
deriving DecidableEq,Repr
def triple (f:Nat→Nat):Triple:=⟨f 1,f 2,f 3⟩
def total3 (x:Triple):Nat:=x.a+x.b+x.c
def joint (x y:Triple):Nat:=max x.a y.a+max x.b y.b+max x.c y.c
def lower3 (x y:Triple):Prop:=x.a≤y.a ∧ x.b≤y.b ∧ x.c≤y.c
instance (x y):Decidable (lower3 x y):=by unfold lower3;infer_instance
structure Sig where
  inc:Triple
  out:Triple
  need:Nat
  supply:Nat
deriving DecidableEq,Repr
def signature (D:Caps) (r s:Item) (E:Extras):Sig:=
  ⟨triple (incoming D r s),triple (own r s E),6-(r.n+s.n),centerPay 6 r+centerPay 6 s⟩
def realizes (small full:Sig):Prop:=lower3 small.inc full.inc ∧ lower3 small.out full.out ∧
   small.need≤full.need ∧ full.supply≤small.supply
instance (x y):Decidable (realizes x y):=by unfold realizes;infer_instance
def compatible (z:Nat) (l r:Sig):Prop:=joint l.out r.inc≤z ∧ joint r.out l.inc≤z ∧
  l.need≤r.supply ∧ r.need≤l.supply
instance (z x y):Decidable (compatible z x y):=by unfold compatible;infer_instance
def light (z:Nat) (s:Sig):Prop:=total3 s.inc≤z ∧ total3 s.out≤z
instance (z s):Decidable (light z s):=by unfold light;infer_instance
theorem weakened {z l r q} (phys:compatible z l r) (sm:realizes q r):compatible z l q:=by
  obtain ⟨a,b,c,d⟩:=phys;obtain ⟨⟨ia,ib,ic⟩,⟨oa,ob,oc⟩,n,s⟩:=sm
  unfold compatible;unfold joint at a b ⊢
  refine ⟨(Nat.add_le_add (Nat.add_le_add (max_le_max_left _ ia) (max_le_max_left _ ib)) (max_le_max_left _ ic)).trans a,
    (Nat.add_le_add (Nat.add_le_add (max_le_max_right _ oa) (max_le_max_right _ ob)) (max_le_max_right _ oc)).trans b,c.trans s,n.trans d⟩

theorem bothLight {z l r} (comp:compatible z l r):light z l ∧ light z r:=by
  obtain ⟨a,b,_,_⟩:=comp;unfold light total3;unfold joint at a b
  omega

open Six18 (dep)
attribute [local irreducible] actual Center19.holders
set_option maxHeartbeats 1400000

theorem linkedCompatible {K bank bank' D D' r s u v E F f c}
    (L:Linked K bank D r s E f c) (H:Linked K bank' D' u v F f (!c))
    (eq:actual K f c=D) (rev:actual K f (!c)=D'):
    compatible D.z (signature D r s E) (signature D' u v F):=by
  have ze:D'.z=D.z:=by rw [←rev,actualFlip,eq];rfl
  have mass (d):dep f d 1 + dep f d 2 + dep f d 3 ≤ (actual K f d).z:=by unfold actual;exact threeDepths _ _
  have a:=mass c;rw [eq] at a
  have b:=mass (!c);rw [rev,ze] at b
  have up (j):max (own r s E j) (incoming D' u v j)≤dep f c j:=
    max_le (L.outward j) (by simpa only [Bool.not_not] using H.inward j)
  have down (j):max (own u v F j) (incoming D r s j)≤dep f (!c) j:=max_le (H.outward j) (L.inward j)
  exact ⟨(Nat.add_le_add (Nat.add_le_add (up 1) (up 2)) (up 3)).trans a,
    (Nat.add_le_add (Nat.add_le_add (down 1) (down 2)) (down 3)).trans b,
    L.demand.trans (by change (Center19.holders K f c).card≤centerPay 6 u+centerPay 6 v;simpa only [Bool.not_not] using H.supply),H.demand.trans L.supply⟩

def smallRight:List Sig:=[
  ⟨⟨3,3,0⟩,⟨6,0,0⟩,6,6⟩,⟨⟨3,3,0⟩,⟨5,1,0⟩,5,6⟩,
  ⟨⟨3,1,1⟩,⟨6,0,0⟩,4,6⟩,⟨⟨3,1,1⟩,⟨5,1,0⟩,4,6⟩]
def rightClause (r s:Item) (E:Extras):Bool:=
  let sig:=signature ⟨6,4,3,3⟩ r s E
  !decide (light 6 sig) || smallRight.any fun q=>decide (realizes q sig)
def leftClause (r s:Item) (E:Extras):Bool:=
  let sig:=signature ⟨6,3,4,3⟩ r s E
  !decide (light 6 sig) || smallRight.all fun q=> !decide (compatible 6 sig q)
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.linkedCompatible
