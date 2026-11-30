import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ProfileTotals
namespace Cached8101.Cross.LinearBudget
open SixCore (core taggedInCore)
open Restricted (omissions)
open ProfileRoute (h v)
attribute [local irreducible] core vertices near pureSigns omissions
set_option maxHeartbeats 750000
structure Weights where
  assign : Nat
  pure : Nat
  fringe : Nat
  demand : Nat
  energy : Nat
  outer : Nat
  omitted : Nat
  pureCap : Nat
  extraCap : Nat
  both : Nat
  solo : Nat
deriving Repr, DecidableEq

def fits (n h v d : Nat) : Prop := n≤h ∧ (0<n → h+v≤d+1) ∧ (2≤n → h+v≤3)
instance (n h v d) : Decidable (fits n h v d):=by unfold fits; infer_instance

def Rules (W : Weights) (k a d : Nat) : Prop :=
  (∀n : Fin 4,∀h : Fin (k+1),∀v : Fin (a-k+1),fits n h v d →
    W.assign*n+W.pure*h+W.fringe*v+W.demand*(h.val*(a-h-v))≤
      W.energy*(n.val*(h.val-1))+W.outer*(n.val*v)+W.pureCap) ∧
  (∀n : Fin 4,∀h : Fin (k+1),∀o : Fin (d+1),fits n h 0 d → h.val+o≤a →
    W.assign*n+W.demand*(h.val*o)≤W.energy*(n.val*(h.val-1))+W.omitted*o+W.extraCap) ∧
  (∀n : Fin 4,∀h : Fin (k+1),fits n h 0 d → 0<h.val →
    (W.assign*n+W.demand*(h.val*min 5 (a-h))≤W.energy*(n.val*(h.val-1))+W.solo) ∧
    (W.assign*n+W.demand*(h.val*min 1 (a-h))≤W.energy*(n.val*(h.val-1))+W.both))
instance (W k a d) : Decidable (Rules W k a d):=by unfold Rules; infer_instance

def bonus (W : Weights) (localHits opposite : Nat) : Nat :=
  if localHits=0 then 0 else if opposite=0 then W.solo else W.both

theorem applyRules (K : Candidate) {f : V→OperandId 20}
    (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c : Bool} (R : ProfileRoute K f c)
    (W : Weights) {d} (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d)
    (rule : Rules W (paired f).card (core K.A K.B c).card d) :
    let N:=R.n; let H:=h K f c; let Vv:=v K f c; let O:=(fun s => (omissions K c s).card)
    (∀s∈pureSigns K f c,W.assign*N s+W.pure*H s+W.fringe*Vv s+W.demand*(H s*O s)≤
        W.energy*(N s*(H s-1))+W.outer*(N s*Vv s)+W.pureCap) ∧
    (∀s∈unpairedCoreSigns K f c,W.assign*N s+W.demand*(H s*O s)≤W.energy*(N s*(H s-1))+W.omitted*O s+W.extraCap) ∧
    (∀s∈mixed K f c,W.assign*N s+W.demand*(H s*O s)≤W.energy*(N s*(H s-1))+bonus W (H s) (h K f (!c) s)) := by
  classical
  let H:=h K f c; let Vv:=v K f c; let N:=R.n; let O:=(fun s => (omissions K c s).card)
  let a:=(core K.A K.B c).card; let k:=(paired f).card
  have sz : (fringe K f c).card+k=a:=by
    dsimp only [k,a]; rw [←taggedCount ho c]; exact Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  have bounds (s) : N s≤3 ∧ H s≤k ∧ Vv s≤a-k ∧ H s+Vv s+O s≤a ∧ fits (N s) (H s) (Vv s) d:=by
    obtain ⟨nh,nc,b1,b2⟩:=R.holdBounds ho pref cap s
    have vh : Vv s≤(fringe K f c).card:=Finset.card_le_card Finset.inter_subset_left
    exact ⟨nc,(Finset.card_le_card Finset.inter_subset_left).trans (taggedCount ho c).le,by omega,
      omissionBudget K ho pref c s,nh,b1,b2⟩
  have zeroFits (s) : fits (N s) (H s) 0 d:=by
    obtain ⟨nh,b1,b2⟩:=(bounds s).2.2.2.2
    exact ⟨nh,fun nz => by have l:=b1 nz; omega,fun two => by have l:=b2 two; omega⟩
  constructor
  · intro s _
    obtain ⟨ns,hs,vs,os,ok⟩:=bounds s
    have ar:=rule.1 ⟨N s,by omega⟩ ⟨H s,by omega⟩ ⟨Vv s,by omega⟩ ok
    have dm:=Nat.mul_le_mul_left W.demand (Nat.mul_le_mul_left (H s) (show O s≤a-H s-Vv s by omega))
    change W.assign*N s+W.pure*H s+W.fringe*Vv s+W.demand*(H s*(a-H s-Vv s))≤_ at ar
    exact (Nat.add_le_add_left dm _).trans ar
  constructor
  · intro s extra
    obtain ⟨ns,hs,_,os,_⟩:=bounds s
    have bound : O s≤d:=ownerOmitPoint K ho c cap extra
    exact rule.2.1 ⟨N s,by omega⟩ ⟨H s,by omega⟩ ⟨O s,by omega⟩ (zeroFits s) (by change H s+O s≤a; omega)
  · intro s mix
    obtain ⟨ns,hs,_,os,ok⟩:=bounds s
    change W.assign*N s+W.demand*(H s*O s)≤W.energy*(N s*(H s-1))+bonus W (H s) _
    by_cases empty : H s=0
    · have no : N s=0:=by have l:=ok.1; omega
      simp [no,empty,bonus]
    have opts:=rule.2.2 ⟨N s,by omega⟩ ⟨H s,by omega⟩ (zeroFits s) (by change 0<H s; omega)
    by_cases other : h K f (!c) s=0
    · have lim:=mixedFive K mix
      have x : O s≤min 5 (a-H s):=le_min lim (by omega)
      have y:=Nat.mul_le_mul_left W.demand (Nat.mul_le_mul_left (H s) x)
      simpa only [bonus,if_neg empty,if_pos other] using (Nat.add_le_add_left y _).trans opts.1
    · have lim:=mixedOtherCap K ho pref tight mix (Nat.pos_of_ne_zero other)
      have x : O s≤min 1 (a-H s):=le_min lim (by omega)
      have y:=Nat.mul_le_mul_left W.demand (Nat.mul_le_mul_left (H s) x)
      simpa only [bonus,if_neg empty,if_neg other] using (Nat.add_le_add_left y _).trans opts.2
end Cached8101.Cross.LinearBudget
#print axioms Cached8101.Cross.LinearBudget.applyRules
