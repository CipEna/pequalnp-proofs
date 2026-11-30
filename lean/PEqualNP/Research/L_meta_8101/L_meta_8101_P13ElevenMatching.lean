import PEqualNP.Research.L_meta_8101.L_meta_8101_P13TriangleBand
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices
set_option maxHeartbeats 900000

theorem tenElevenDegrees {A B:Finset V} {c} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (sz:(A.card=10 ∧ B.card=11) ∨ (A.card=11 ∧ B.card=10)) (e:edges A B=17):∀l∈B,degree A l=1 ∨ degree A l=2:=by
  have test (a b:Nat) (p:a=10 ∧ b=11 ∨ a=11 ∧ b=10):∀d:Fin 6,admissibleDegree a b 17 d.val=true → d.val=1 ∨ d.val=2:=by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  intro l lm
  exact test _ _ sz ⟨degree A l,Nat.lt_succ_of_le (maxDegree _ _)⟩ (by simpa only [e] using selectedDegree ap bp lm)

theorem Packing.tenElevenNoTriple {A B T M J} {c} (D:Packing T M J) (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (ta:T⊆A) (mb:M⊆B) (sz:(A.card=10 ∧ B.card=11) ∨ (A.card=11 ∧ B.card=10)) (e:edges A B=17)
    (s):(D.group s).card≤2:=by
  by_contra! h
  have max:=D.groupCapThree s
  have tri:=D.tripleSpill ap bp ta mb (s:=s) (by omega) (by rcases sz with h|h <;> omega) (by rcases sz with h|h <;> omega)
  obtain ⟨p,pm,dp⟩:=tri
  have deg:=tenElevenDegrees bp (by simpa only [Bool.not_not] using ap) (sz.elim (fun h=>Or.inr ⟨h.2,h.1⟩) (fun h=>Or.inl ⟨h.2,h.1⟩)) ((symmetric B A).trans e) p (ta (Finset.mem_filter.mp pm).1)
  rcases deg with h|h <;> omega

theorem tenElevenFreeCap {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (sz:((core K.A K.B c).card=10 ∧ (core K.A K.B (!c)).card=11) ∨ ((core K.A K.B c).card=11 ∧ (core K.A K.B (!c)).card=10))
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=17):
    (paired f).card≤2*(freeFor K f c).card+(BlockBudget.actual K f c).y:=by
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let G:=freeAssigned F ho pref
  let D:=G.clearPacking
  have upper (s) (_:s∈freeFor K f c):(D.group s).card≤2:=D.tenElevenNoTriple
    (fun _ h=>mem_sameColor.mpr (coreMem.mp h).1) (fun _ h=>mem_sameColor.mpr (coreMem.mp h).1)
    (G.clean.trans (taggedInCore ho pref c)) (taggedInCore ho pref (!c)) sz e s
  have sum:=Finset.sum_le_sum upper
  rw [D.groupSum,Finset.sum_const,smul_eq_mul,Nat.mul_comm] at sum
  have gap:=missedCost (tagged f c) (fringe K f (!c))
  change (tagged f c).card≤G.C.card+(BlockBudget.actual K f c).y at gap
  rw [taggedCount ho] at gap
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.tenElevenFreeCap

