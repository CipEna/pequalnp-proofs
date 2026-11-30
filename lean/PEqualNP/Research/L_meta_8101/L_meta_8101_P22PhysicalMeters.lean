import PEqualNP.Research.L_meta_8101.L_meta_8101_P22DegreeSplit
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (h v)
open FreeRoute (G g B b)
attribute [local irreducible] core near vertices
set_option maxHeartbeats 1600000

def liveTags (t g:Nat):Nat:=if g=0 then 0 else if g=1 then t-1 else t
structure Meter where
  dirty : Nat
  hot : Nat
deriving DecidableEq,Repr
noncomputable def meter (K:Candidate) (f:V→OperandId 20) (c:Bool):Meter:=
  ⟨((tagged f c).filter fun p=>0<degree (fringe K f (!c)) p).card,
    ∑p∈tagged f c,(degree (tagged f (!c)) p-1)⟩
theorem occupiedSplit (T:Finset V) (D:V→Nat):
    (T.filter fun p=>0<D p).card+(∑p∈T,(D p-1))=∑p∈T,D p:=by
  classical
  rw [Finset.card_filter,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _=>by split <;> omega)
theorem actualDirty {K f c} (s:OperandId 20):
    h K f c s-g K f c s≤(meter K f c).dirty:=by
  simpa only [Bool.not_not,meter] using (dirtyTag (K:=K) (f:=f) (c:=!c) (s:=s))
theorem actualHot {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) (s):
    g K f c s*(F.t s-2)≤(meter K f c).hot:=by
  have sub:G K f c s⊆tagged f c:=fun _ q=>FreeRoute.taggedClearMem q
  have low:∀p∈G K f c s,F.t s-2≤degree (tagged f (!c)) p-1:=by
    intro p pm;have hh:=taggedCenter F ho pref pm;omega
  have one:=Finset.sum_le_sum low
  change _≤∑p∈tagged f c,(degree (tagged f (!c)) p-1)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (f:=fun p=>degree (tagged f (!c)) p-1) sub)
  simpa only [Finset.sum_const,smul_eq_mul] using one

theorem groupLive {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) (s):
    liveTags (F.t s) (g K f c s)≤∑p∈F.group s,if 0<degree (tagged f c) (R.toPacking.mate p) then 1 else 0:=by
  classical
  let active:V→Prop:=fun p=>0<degree (tagged f c) (R.toPacking.mate p)
  change _≤∑p∈F.group s,if active p then 1 else 0
  rw [←Finset.card_filter]
  unfold liveTags
  split
  · exact Nat.zero_le _
  split
  · rename_i eq
    obtain ⟨q,qg⟩:=Finset.card_pos.mp (show 0<(G K f c s).card by change 0<g K f c s;omega)
    have sub:(F.group s).erase q⊆(F.group s).filter active:=by
      intro p pm;obtain ⟨ne,pg⟩:=Finset.mem_erase.mp pm
      exact Finset.mem_filter.mpr ⟨pg,Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr
        ⟨FreeRoute.taggedClearMem qg,F.forces ho pref pg (Finset.mem_union_left _ qg) (Ne.symm ne)⟩⟩⟩
    exact Finset.pred_card_le_card_erase.trans (Finset.card_le_card sub)
  · have sub:F.group s⊆(F.group s).filter active:=by
      intro p pg;refine Finset.mem_filter.mpr ⟨pg,?_⟩
      have low:=backTagDegree F ho pref pg;dsimp [active];omega
    exact Finset.card_le_card sub

theorem backTotal {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (need:OperandId 20→Nat) (fee:V→Nat)
    (group:∀s∈freeFor K f c,need s≤∑p∈F.group s,fee (R.toPacking.mate p)):
    (∑s∈freeFor K f c,need s)≤∑y∈tagged f (!c),fee y:=by
  classical
  have all:=Finset.sum_le_sum group
  have map:(tagged f c:Set V).MapsTo F.label ↑(freeFor K f c):=fun p pt=>F.labels p pt
  unfold FreeRoute.group at all;rw [Finset.sum_fiberwise_of_maps_to map] at all
  refine all.trans ?_
  rw [←Finset.sum_image R.toPacking.unique]
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates)

theorem physicalMeters {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f):
    (∑s∈freeFor K f c,F.t s*(b K f c s-1))+(meter K f (!c)).dirty≤(actual K f c).x ∧
    (∑s∈freeFor K f c,liveTags (F.t s) (g K f c s))+(meter K f (!c)).hot≤(actual K f c).z:=by
  classical
  let Q:=tagged f (!c);let U:=fringe K f c;let A:=tagged f c
  have extra:=backTotal F (fun s=>F.t s*(b K f c s-1)) (fun y=>degree U y-1) (by
    intro s _;have low:=Finset.sum_le_sum (s:=F.group s) (fun p pg=>Nat.sub_le_sub_right (backFringeDegree F ho pref pg) 1)
    simpa only [Finset.sum_const,smul_eq_mul] using low)
  have live:=backTotal F (fun s=>liveTags (F.t s) (g K f c s)) (fun y=>if 0<degree A y then 1 else 0)
    (fun s _=>groupLive F ho pref s)
  rw [←Finset.card_filter] at live
  have fr:=occupiedSplit Q (degree U);have tg:=occupiedSplit Q (degree A)
  have eqF:(meter K f (!c)).dirty=(Q.filter fun y=>0<degree U y).card:=by simp only [meter,Q,U,Bool.not_not]
  have eqT:(meter K f (!c)).hot=∑y∈Q,(degree A y-1):=by simp only [meter,Q,A,Bool.not_not]
  rw [eqF,eqT]
  change _≤(∑y∈Q,degree U y) ∧ _≤∑y∈Q,degree A y
  change _≤∑y∈Q,(degree U y-1) at extra
  change _≤(Q.filter fun y=>0<degree A y).card at live
  omega
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.physicalMeters
