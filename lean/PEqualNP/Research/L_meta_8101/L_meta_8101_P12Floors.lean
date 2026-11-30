import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ClashCuts
namespace Cached8101.Cross
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
theorem cappedFreeNoClash (K : Candidate) {f} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    (c : Bool) (h d b : Nat) (forward:min (paired f).card (edges (tagged f c) (fringe K f (!c)))≤d)
    (reverse:min (paired f).card (edges (tagged f (!c)) (fringe K f c))≤b) :
    ¬Assigned.Clash h (freeFor K f c).card (freeFor K f (!c)).card (paired f).card d b
      (edges (tagged f c) (tagged f (!c))):=by
  obtain ⟨R⟩:=getProfile K ho pref c; obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨G⟩:=getProfile K ho pref (!c); obtain ⟨U⟩:=blockedFreeRoute K ho pref G
  let D:=freeAssigned F ho pref; let E:=freeAssigned U ho pref
  have h0 : (tagged f c).card≤D.C.card+d:=by
    have le:=missedCost (tagged f c) (fringe K f (!c))
    have eq:=taggedCount ho c
    change (tagged f c).card≤(clearOf (tagged f c) (fringe K f (!c))).card+d
    omega
  have h1 : (tagged f (!c)).card≤E.C.card+b:=by
    change _≤(clearOf (tagged f (!c)) (fringe K f (!(!c)))).card+b
    simp only [Bool.not_not]; have le:=missedCost (tagged f (!c)) (fringe K f c); have eq:=taggedCount ho (!c); omega
  obtain ⟨l,lm,ls⟩:=D.observed h d h0
  obtain ⟨r,rm,rs⟩:=E.observed h b h1
  simp only [Bool.not_not] at rs
  rw [symmetric (tagged f (!c)) (tagged f c)] at rs
  rw [taggedCount ho c] at lm
  rw [taggedCount ho (!c)] at rm
  exact Assigned.pairedFits lm ls rm rs
theorem Assigned.clashDown {h j i k d b v w} (le:v≤w) (bad:Assigned.Clash h j i k d b w):Assigned.Clash h j i k d b v:=by
  have up {q wt} {l : Assigned.Ledger} (lm:l∈Assigned.summaries h q k wt v) : l∈Assigned.summaries h q k wt w:=by
    obtain ⟨m,e⟩:=List.mem_filter.mp (List.mem_eraseDups.mp lm)
    exact List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨m,decide_eq_true ((of_decide_eq_true e).trans le)⟩)
  apply List.all_eq_true.mpr
  intro l lm; apply List.all_eq_true.mpr; intro r rm
  have old:=List.all_eq_true.mp (List.all_eq_true.mp bad l (up lm)) r (up rm)
  simp only [Bool.not_eq_true'] at old ⊢
  unfold Assigned.compatible at old ⊢
  simp only [decide_eq_false_iff_not] at old ⊢
  rintro ⟨a,b,c,e⟩; exact old ⟨by omega,by omega,by omega,by omega⟩

namespace BlockBudget
def scoreRules : List (Nat×Nat×Nat):=[(0,8,14),(1,1,13),(1,8,12),(2,2,11),(2,8,10),(3,3,8),(3,8,7),(4,8,4),(5,8,2)]
def ScoreFloor (D:Caps):Prop:=∀r∈scoreRules,min 8 D.y≤r.1 → min 8 D.x≤r.2.1 → r.2.2≤D.z
instance (D):Decidable (ScoreFloor D):=by unfold ScoreFloor; infer_instance
theorem scoreRulesChecked : ∀r∈scoreRules,Assigned.Clash 1 3 3 8 r.1 r.2.1 (r.2.2-1):=by
  intro r rm; simp only [scoreRules,List.mem_cons,List.not_mem_nil,or_false] at rm
  rcases rm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem eightFloor (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) (c:Bool)
    (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3) : ScoreFloor (actual K f c):=by
  have parts:=partsCount K ho c
  have m:(mixed K f c).card=0:=by omega
  have sz (s) : (mixed K f s).card+(pureSigns K f s).card=(freeFor K f s).card:=
    Finset.card_sdiff_add_card_eq_card pureSubsetFree
  have sa:=sz c; have sb:=sz (!c); rw [mixed_swap] at sb
  intro r rm y x
  have h:=cappedFreeNoClash K ho pref c 1 r.1 r.2.1 (by rw [k];exact y) (by rw [k,symmetric (tagged f (!c)) (fringe K f c)]; exact x)
  rw [←sa,←sb,m,p,q,k] at h
  by_contra! fail
  exact h (Assigned.clashDown (by change (actual K f c).z≤r.2.2-1; omega) (scoreRulesChecked r rm))

end BlockBudget
end Cached8101.Cross
#print axioms Cached8101.Cross.BlockBudget.eightFloor
