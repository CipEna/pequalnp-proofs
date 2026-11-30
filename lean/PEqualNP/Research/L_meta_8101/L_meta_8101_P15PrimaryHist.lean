import PEqualNP.Defs
namespace Cached8101.PrimaryHist
structure Hist where
  h0:Nat
  h1:Nat
  h2:Nat
  h3:Nat
deriving Repr, DecidableEq
def Hist.slots (h:Hist):Nat:=h.h0+h.h1+h.h2+h.h3
def Hist.mass (h:Hist):Nat:=h.h1+2*h.h2+3*h.h3
def Hist.energy (h:Hist):Nat:=2*h.h2+6*h.h3
def Hist.low (h:Hist):Nat:=if 0<h.h0 then 0 else if 0<h.h1 then 1 else if 0<h.h2 then 2 else 3
def baseCost (n:Nat):Nat:=n*(n-1)
def hist {α:Type} (S:Finset α) (n:α→Nat):Hist:=
  ⟨(S.filter fun i=>n i=0).card,(S.filter fun i=>n i=1).card,(S.filter fun i=>n i=2).card,(S.filter fun i=>n i=3).card⟩
set_option maxHeartbeats 700000
theorem totals {α:Type} (S:Finset α) (n:α→Nat) (bound:∀i∈S,n i≤3):
    (hist S n).slots=S.card ∧ (hist S n).mass=∑i∈S,n i ∧ (hist S n).energy=∑i∈S,baseCost (n i):=by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hist,Hist.slots,Hist.mass,Hist.energy]
  | @insert i S absent ih =>
    have cap:=bound i (Finset.mem_insert_self ..)
    obtain ⟨t,u,v⟩:=ih (fun j jm=>bound j (Finset.mem_insert_of_mem jm))
    have zz (s:Nat):i∉S.filter (fun j=>n j=s):=fun h=>absent (Finset.mem_filter.mp h).1
    rcases (show n i=0 ∨ n i=1 ∨ n i=2 ∨ n i=3 by omega) with e|e|e|e <;>
      simp [hist,Hist.slots,Hist.mass,Hist.energy,Finset.filter_insert,Finset.sum_insert,absent,e,zz,baseCost] at t u v ⊢ <;> omega

theorem lowLe {α:Type} {S:Finset α} {n:α→Nat} {i} (mem:i∈S):(hist S n).low≤n i:=by
  let H:=hist S n
  have pos (k:Nat) (eq:n i=k):0<(S.filter fun j=>n j=k).card:=Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨mem,eq⟩⟩
  change H.low≤n i
  by_cases a:0<H.h0
  · simp [Hist.low,a]
  have z:n i≠0:=fun e=>a (pos 0 e)
  by_cases b:0<H.h1
  · simp only [Hist.low,a,ite_false,b,ite_true];omega
  have o:n i≠1:=fun e=>b (pos 1 e)
  by_cases c:0<H.h2
  · simp only [Hist.low,a,ite_false,b,c,ite_true];omega
  have t:n i≠2:=fun e=>c (pos 2 e)
  simp only [Hist.low,a,ite_false,b,c];omega

def all (s:Nat):List Hist:=((List.range (s+1)).flatMap fun i=>
  (List.range (s-i+1)).flatMap fun j=>(List.range (s-i-j+1)).map fun k=>⟨i,j,k,s-i-j-k⟩)
theorem listed (h:Hist):h∈all h.slots:=by
  obtain ⟨i,j,k,l⟩:=h
  simp only [all,Hist.slots,List.mem_flatMap,List.mem_range,List.mem_map]
  exact ⟨i,by omega,j,by omega,k,by omega,by congr 1 <;> omega⟩
theorem pad (h:Hist) {s} (le:h.slots≤s):∃g∈all s,g.mass=h.mass ∧ g.energy=h.energy:=by
  let g:Hist:=⟨h.h0+(s-h.slots),h.h1,h.h2,h.h3⟩
  have gs:g.slots=s:=by dsimp [g,Hist.slots] at *;omega
  exact ⟨g,gs ▸ listed g,rfl,rfl⟩
end Cached8101.PrimaryHist
#print axioms Cached8101.PrimaryHist.totals

