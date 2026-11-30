import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ValidRows
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open FreeRoute (g b)
open Restricted (omissions)
attribute [local irreducible] near core vertices pureSigns omissions
set_option maxHeartbeats 950000
theorem applyRows (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c : Bool} (R : ProfileRoute K f c) (F : FreeRoute K f c R)
    (W : Weights) {C d r}
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d)
    (row : ∀p∈core K.A K.B c,degree (core K.A K.B (!c)) p≤r) (window : Within (actual K f c) C)
    (rule : Rules W (paired f).card (core K.A K.B c).card d r C) :
    let N:=R.n; let H:=h K f c; let Vv:=v K f c; let O:=fun s => (omissions K c s).card
    let T:=F.t; let G:=g K f c; let B:=b K f c
    (∀s∈pureSigns K f c,common W (N s) (T s) (H s) (O s)+W.pure*H s+W.fringe*Vv s+W.clearTag*G s+W.clearFr*B s≤
      cost W (N s) (H s) (T s) (G s)+W.outer*(N s*Vv s)+W.clearOut*(T s*B s)+W.pureCap) ∧
    (∀s∈unpairedCoreSigns K f c,extraRow W (N s) (H s) (O s)) ∧
    (∀s∈mixed K f c,common W (N s) (T s) (H s) (O s)≤cost W (N s) (H s) (T s) (G s)+bonus W (H s) (h K f (!c) s)) := by
  classical
  let H:=h K f c; let Vv:=v K f c; let N:=R.n; let T:=F.t; let G:=g K f c; let B:=b K f c
  let O:=fun s => (omissions K c s).card
  let k:=(paired f).card; let a:=(core K.A K.B c).card
  have sz : (fringe K f c).card+k=a:=by
    dsimp only [k,a]; rw [←taggedCount ho c]; exact Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  obtain ⟨prim,clr⟩:=validRows K ho pref R F cap row window
  have limits (s) : H s≤k ∧ N s≤min 3 (H s) ∧ Vv s≤a-k ∧ T s≤H s ∧ G s≤H s ∧ B s≤Vv s ∧ H s+Vv s+O s≤a:=by
    obtain ⟨nh,n3,_,_⟩:=R.holdBounds ho pref cap s
    have vh : Vv s≤(fringe K f c).card:=Finset.card_le_card Finset.inter_subset_left
    have cl:=FreeRoute.clearBounds K f c s
    exact ⟨(Finset.card_le_card Finset.inter_subset_left).trans (taggedCount ho c).le,le_min n3 nh,by omega,
      Finset.card_le_card (F.inHeld s),cl.1,cl.2.1,omissionBudget K ho pref c s⟩
  have cm (s o) (le : O s≤o) : common W (N s) (T s) (H s) (O s)≤common W (N s) (T s) (H s) o:=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)) _
  constructor
  · intro s sp; obtain ⟨hs,ns,vs,ts,gs,bs,os⟩:=limits s
    have sf : s∈freeFor K f c:=pureSubsetFree sp
    have good:=rule.1 ⟨H s,by omega⟩ ⟨N s,by change N s<min 3 (H s)+1; omega⟩ ⟨Vv s,by omega⟩
      (prim s (Finset.mem_union_left _ sf)) ⟨T s,Nat.lt_succ_of_le ts⟩ ⟨G s,Nat.lt_succ_of_le gs⟩ ⟨B s,Nat.lt_succ_of_le bs⟩ (clr s sf)
    change common W (N s) (T s) (H s) (a-H s-Vv s)+W.pure*H s+W.fringe*Vv s+W.clearTag*G s+W.clearFr*B s≤_ at good
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (cm s _ (show O s≤a-H s-Vv s by omega)) _) _) _) _).trans good
  constructor
  · intro s se; obtain ⟨hs,ns,_,_,_,_,os⟩:=limits s
    have small:=ownerOmitPoint K ho c cap se
    have lim : O s≤min d (a-H s):=le_min small (by omega)
    exact rule.2.1 ⟨H s,by omega⟩ ⟨N s,by change N s<min 3 (H s)+1; omega⟩
      (primaryZero (prim s (Finset.mem_union_right _ se))) ⟨O s,by change O s<min d (a-H s)+1; omega⟩
  · intro s sm; obtain ⟨hs,ns,vs,ts,gs,bs,os⟩:=limits s
    have sf : s∈freeFor K f c:=(Finset.mem_sdiff.mp sm).1
    change common W (N s) (T s) (H s) (O s)≤cost W (N s) (H s) (T s) (G s)+bonus W (H s) _
    by_cases nil : H s=0
    · have n0 : N s=0:=by omega
      have t0 : T s=0:=by omega
      simp [nil,n0,t0,common,cost,LinearBudget.bonus,en,ce]
    have opts:=rule.2.2 ⟨H s,by omega⟩ (Nat.pos_of_ne_zero nil) ⟨N s,by change N s<min 3 (H s)+1; omega⟩
      (primaryZero (prim s (Finset.mem_union_left _ sf))) ⟨T s,Nat.lt_succ_of_le ts⟩ ⟨G s,Nat.lt_succ_of_le gs⟩ (clearZero (clr s sf))
    by_cases other : h K f (!c) s=0
    · simpa only [bonus,LinearBudget.bonus,ite_eq_right nil,ite_eq_left other] using
        (cm s _ (le_min (mixedFive K sm) (by omega : O s≤a-H s))).trans opts.1
    · simpa only [bonus,LinearBudget.bonus,ite_eq_right nil,ite_eq_right other] using
        (cm s _ (le_min (mixedOtherCap K ho pref tight sm (Nat.pos_of_ne_zero other)) (by omega : O s≤a-H s))).trans opts.2
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.applyRows
