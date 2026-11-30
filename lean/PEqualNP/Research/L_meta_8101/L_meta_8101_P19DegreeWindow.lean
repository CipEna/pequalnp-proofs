import PEqualNP.Research.L_meta_8101.L_meta_8101_P19OwnerModel
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourClear
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open Six18 (dep)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1400000

def strongBack (r:Item) (j:Nat):Nat:=if j<r.g then r.t else 0
def own (r s:Item) (E:Extras) (j:Nat):Nat:=max (primary r s E j) (max
  (if j=1 then Six18.supp r+Six18.supp s else 0) (max (strongBack r j) (strongBack s j)))
def incoming (D:Caps) (r s:Item) (j:Nat):Nat:=max (max (Six18.inc j r) (Six18.inc j s))
    (if j<r.t ∧ j<s.t then 6-D.y else 0)
def layers (v:Nat→Nat):Nat:=v 1+v 2+v 3

theorem actualOwn {K f c i j E} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (ij:i≠j) (pair:pureSigns K f c={i,j})
    (claimed:∀d,primary (pureItem R F i) (pureItem R F j) E d≤dep f c d) (d:Nat):
    own (pureItem R F i) (pureItem R F j) E d≤dep f c d:=by
  have one:=Bare16.firstLayer F ho pref;rw [pair,Finset.sum_pair ij] at one
  have first:(if d=1 then Six18.supp (pureItem R F i)+Six18.supp (pureItem R F j) else 0)≤dep f c d:=by
    split
    · rename_i eq;subst d;exact one
    · exact Nat.zero_le _
  have high (u):strongBack (pureItem R F u) d≤dep f c d:=by
    unfold strongBack;split
    · rename_i lt;exact Six18.backupDepth F ho pref lt
    · exact Nat.zero_le _
  exact max_le (claimed d) (max_le first (max_le (high i) (high j)))

theorem actualIncoming {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (ij:i≠j) (two:freeFor K f c={i,j})
    (k:(paired f).card=6) (d:Nat):
    incoming (actual K f c) (pureItem R F i) (pureItem R F j) d≤dep f (!c) d:=by
  classical
  let T:=tagged f c;let M:=tagged f (!c)
  have dest:dep f (!c) d=(depth M T d).card:=by simp only [dep,Bool.not_not,M,T]
  rw [dest]
  have bound (s):Six18.inc d (pureItem R F s)≤(depth M T d).card:=by
    change (if d<F.t s then FreeRoute.g K f c s else 0)≤_;split
    · exact F.clearedDepth ho pref ‹_›
    · exact Nat.zero_le _
  apply max_le (max_le (bound i) (bound j));split
  · rename_i hi
    have sub:Fringe18.clean K f c⊆depth M T d:=by
      rw [Fringe18.cleanUnion F two];apply Finset.union_subset
      · intro p pm;exact Finset.mem_filter.mpr ⟨FreeRoute.taggedClearMem pm,by
          have h:=F.clearIncoming ho pref pm;change d≤degree (tagged f (!c)) p;change d<F.t i ∧ d<F.t j at hi;omega⟩
      · intro p pm;exact Finset.mem_filter.mpr ⟨FreeRoute.taggedClearMem pm,by
          have h:=F.clearIncoming ho pref pm;change d≤degree (tagged f (!c)) p;change d<F.t i ∧ d<F.t j at hi;omega⟩
    have low:=missedCost T (fringe K f (!c));change T.card≤(Fringe18.clean K f c).card+(actual K f c).y at low
    have tc:T.card=6:=(taggedCount ho c).trans k
    have cc:=Finset.card_le_card sub;omega
  · exact Nat.zero_le _

def within (D:Caps) (r s:Item) (E:Extras):Prop:=layers (own r s E)≤D.z
instance (D r s E):Decidable (within D r s E):=by unfold within;infer_instance
def starRoom (D:Caps) (r s:Item) (E:Extras):Prop:=own r s E 1+max 1 (own r s E 2)+max 1 (own r s E 3)≤D.z
instance (D r s E):Decidable (starRoom D r s E):=by unfold starRoom;infer_instance

theorem withinActual {K f c} {r s:Item} {E:Extras} (lo:∀d,own r s E d≤dep f c d):
    within (actual K f c) r s E:=by
  have cap:=threeDepths (tagged f c) (tagged f (!c))
  exact (Nat.add_le_add (Nat.add_le_add (lo 1) (lo 2)) (lo 3)).trans cap

theorem roomActual {K f c} {r s:Item} {E:Extras} (lo:∀d,own r s E d≤dep f c d) (star:1≤dep f c 3):
    starRoom (actual K f c) r s E:=by
  have sub:depth (tagged f c) (tagged f (!c)) 3⊆depth (tagged f c) (tagged f (!c)) 2:=by
    intro p pm;obtain ⟨pt,d⟩:=Finset.mem_filter.mp pm;exact Finset.mem_filter.mpr ⟨pt,by omega⟩
  have two:1≤dep f c 2:=star.trans (Finset.card_le_card sub)
  exact (Nat.add_le_add (Nat.add_le_add (lo 1) (max_le two (lo 2))) (max_le star (lo 3))).trans (threeDepths _ _)
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.actualIncoming
