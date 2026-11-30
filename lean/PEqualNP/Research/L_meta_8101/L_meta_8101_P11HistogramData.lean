import PEqualNP.Research.L_meta_8101.L_meta_8101_P11JointHolderMass
namespace Cached8101.Cross.Density
structure Hist where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
deriving DecidableEq, Repr
def Hist.count (h : Hist) := h.h0+h.h1+h.h2+h.h3+h.h4+h.h5
def Hist.mass (h : Hist) := h.h1+2*h.h2+3*h.h3+4*h.h4+5*h.h5
def Hist.pairs (h : Hist) := h.h2+3*h.h3+6*h.h4+10*h.h5
def Hist.tail (h : Hist) := h.h3+2*h.h4+3*h.h5
def Hist.even (h : Hist) := h.h0+h.h2+h.h4
def Hist.odd (h : Hist) := h.h1+h.h3+h.h5
def Hist.parity (h : Hist) (a : Nat) := if a%2=0 then h.odd else h.even
def live (A B : Finset V) : Hist := let h:=frequency A B; ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩
theorem equations (A B : Finset V) :
    (live A B).count=B.card ∧ (live A B).mass=edges A B ∧ (live A B).pairs=pairSum A B:=histEquations A B
theorem realTail (A B : Finset V) : (live A B).tail=excess A B 2:=by
  have h:=weightedFrequency A B (fun d => d-2)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at h
  norm_num at h
  change frequency A B 3+2*frequency A B 4+3*frequency A B 5=_
  unfold excess; rw [h]; omega
theorem parityCount (A B : Finset V) : (live A B).parity A.card=(B.filter fun y=>degree A y%2≠A.card%2).card:=by
  have h:=weightedFrequency A B (fun d => if d%2≠A.card%2 then 1 else 0)
  simp only [←Finset.card_filter,Finset.sum_range_succ,Finset.sum_range_zero] at h
  dsimp [Hist.parity,Hist.even,Hist.odd,live]
  by_cases par : A.card%2=0
  · simp [par] at h ⊢; omega
  · have other : A.card%2=1:=by omega
    simp [other] at h ⊢; omega
def AllowedWeight (w : Nat) : Prop := w=0 ∨ w=8 ∨ w=12 ∨ w=16
instance (w) : Decidable (AllowedWeight w):=by unfold AllowedWeight; infer_instance
theorem paritySplit {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) :
    AllowedWeight ((live A B).parity A.card+(live A (sameColor (!c) \ B)).parity A.card):=by
  let P (y : V):=degree A y%2≠A.card%2
  have weight:=exceptionWeights ap
  rw [parityCount,parityCount]
  change AllowedWeight ((B.filter P).card+(((sameColor (!c)) \ B).filter P).card)
  have part:=Finset.sum_sdiff (f:=fun y => if P y then 1 else (0:Nat)) bp
  simp only [←Finset.card_filter] at part
  rw [Nat.add_comm,part]; exact weight
end Cached8101.Cross.Density
