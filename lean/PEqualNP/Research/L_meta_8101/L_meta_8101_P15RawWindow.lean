import PEqualNP.Research.L_meta_8101.L_meta_8101_P15PrimaryHist
namespace Cached8101.Cross
open PrimaryHist
set_option maxHeartbeats 950000

/-- Pure-label and remaining-label primary group sizes. Empty remaining slots
are allowed. Both costs concern the same injective physical partner map. -/
def PrimaryWindow (k p other u z x:Nat):Prop:=
  ∃g∈PrimaryHist.all p,∃e∈PrimaryHist.all other,
    g.mass+e.mass=k ∧ g.energy+e.energy+g.low*e.mass≤z ∧ g.low*u≤x
instance (k p other u z x):Decidable (PrimaryWindow k p other u z x):=by unfold PrimaryWindow;infer_instance

theorem labelCharge {n h m:Nat} (nh:n≤h) (low:m≤n):baseCost n+m*(h-n)≤n*(h-1):=by
  cases n with
  | zero =>
    have em:m=0:=by omega
    simp [em,baseCost]
  | succ n =>
    have he:h-1=(n+1-1)+(h-(n+1)):=by omega
    rw [he,Nat.mul_add];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ low) _

theorem rawWindow {α:Type} [DecidableEq α] (J P:Finset α) (pj:P⊆J) (N H Vv:α→Nat)
    (k u z x other:Nat) (xcount:(J\P).card≤other) (bound:∀s,N s≤3) (nh:∀s,N s≤H s)
    (sums:∑s∈J,N s=k) (coverage:k≤∑s∈P,H s) (coverU:u≤∑s∈P,Vv s)
    (budget:(∑s∈J,N s*(H s-1))≤z ∧ (∑s∈J,N s*Vv s)≤x):
    PrimaryWindow k P.card other u z x:=by
  classical
  let X:=J\P
  let G:=hist P N;let E:=hist X N
  have partition (g:α→Nat):(∑s∈X,g s)+(∑s∈P,g s)=∑s∈J,g s:=Finset.sum_sdiff pj
  have gn:=totals P N (fun s _=>bound s);have en:=totals X N (fun s _=>bound s)
  change G.slots=P.card ∧ G.mass=∑s∈P,N s ∧ G.energy=∑s∈P,baseCost (N s) at gn
  change E.slots=X.card ∧ E.mass=∑s∈X,N s ∧ E.energy=∑s∈X,baseCost (N s) at en
  have low {s} (sm:s∈P):G.low≤N s:=lowLe sm
  have pay: (∑s∈P,(H s-N s))+(∑s∈P,N s)=∑s∈P,H s:=by
    rw [←Finset.sum_add_distrib];exact Finset.sum_congr rfl (fun s _=>Nat.sub_add_cancel (nh s))
  have sumN:=partition N
  have delta: E.mass≤∑s∈P,(H s-N s):=by rw [en.2.1];omega
  have partP:=Finset.sum_le_sum (s:=P) (fun s sm=>labelCharge (nh s) (low sm))
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at partP
  have partX:=Finset.sum_le_sum (s:=X) (fun s _=>Nat.mul_le_mul_left (N s) (Nat.sub_le_sub_right (nh s) 1))
  change (∑s∈X,baseCost (N s))≤∑s∈X,N s*(H s-1) at partX
  have ec:=partition (fun s=>N s*(H s-1))
  have weighted:=Nat.mul_le_mul_left G.low delta
  have charged:G.energy+E.energy+G.low*E.mass≤z:=by rw [gn.2.2,en.2.2];omega
  have demand:G.low*u≤x:=calc
    _ ≤ G.low*∑s∈P,Vv s := Nat.mul_le_mul_left _ coverU
    _ = ∑s∈P,G.low*Vv s := Finset.mul_sum ..
    _ ≤ ∑s∈P,N s*Vv s := Finset.sum_le_sum (fun s sm=>Nat.mul_le_mul_right _ (low sm))
    _ ≤ ∑s∈J,N s*Vv s := Finset.sum_le_sum_of_subset pj
    _ ≤ _ := budget.2
  obtain ⟨E',listedE,mc,co⟩:=pad E (en.1.le.trans xcount)
  refine ⟨G,(gn.1 ▸ listed G),E',listedE,?_,?_,demand⟩
  · rw [mc,gn.2.1,en.2.1];omega
  · rw [mc,co];exact charged
end Cached8101.Cross
#print axioms Cached8101.Cross.rawWindow
