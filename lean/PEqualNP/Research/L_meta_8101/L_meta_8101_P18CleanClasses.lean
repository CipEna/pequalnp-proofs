import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FringeCapacity
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
open FreeRoute (G B)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1400000
/-- A clear tagged client contributes to both the client count and the clear-holder count of its assigned sign. -/
theorem cleanClientBudget {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (ho:∀p,Owns K.A K.B p (f p)):
    (paired f).card≤(∑s∈freeFor K f c,min (F.t s) (FreeRoute.g K f c s))+(actual K f c).y:=by
  classical
  let T:=tagged f c;let U:=fringe K f (!c);let C:=clearOf T U
  let I:=fun s:OperandId 20=>C.filter fun p=>F.label p=s
  have map:(C:Set V).MapsTo F.label ↑(freeFor K f c):=fun p pm=>F.labels p (Finset.mem_sdiff.mp pm).1
  have sum:(∑s∈freeFor K f c,(I s).card)=C.card:=by
    simpa only [I,Finset.sum_const,smul_eq_mul,Nat.mul_one] using Finset.sum_fiberwise_of_maps_to map (fun _=>(1:Nat))
  have cap (s):(I s).card≤min (F.t s) (FreeRoute.g K f c s):=by
    apply le_min
    · apply Finset.card_le_card;intro p pm;obtain ⟨pc,ps⟩:=Finset.mem_filter.mp pm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp pc).1,ps⟩
    · apply Finset.card_le_card;intro p pm;obtain ⟨pc,ps⟩:=Finset.mem_filter.mp pm
      obtain ⟨pt,clear⟩:=Finset.mem_sdiff.mp pc
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨pt,ps ▸ F.holds p pt⟩,clear⟩
  have upper:=Finset.sum_le_sum (s:=freeFor K f c) fun s _=>cap s
  rw [sum] at upper
  have needed:=missedCost T U
  change T.card≤C.card+(actual K f c).y at needed
  exact (taggedCount ho c).symm.le.trans (needed.trans (Nat.add_le_add_right upper _))

abbrev CRow:=Bare16.BRow
noncomputable abbrev back {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (s:OperandId 20):CRow:=Bare16.pureBack F s
def service (r:CRow):Nat:=fringePay r.t r.g 3
def bounded (r:CRow):Prop:=r.t≤6 ∧ r.g≤6 ∧ r.b≤21 ∧
  (2≤r.t → r.g+r.b≤1+(2-(r.t-r.g))) ∧ (2≤r.g+r.b → r.t≤1+(2-r.b))
instance (r):Decidable (bounded r):=by unfold bounded;infer_instance
def compatible (r s:CRow):Prop:=r.t+s.t=6 ∧ 4≤min r.t r.g+min s.t s.g ∧ 3≤service r+service s
instance (r s):Decidable (compatible r s):=by unfold compatible;infer_instance
def classes (r s:CRow):Prop:=(r=⟨3,1,0⟩ ∧ s=⟨3,3,0⟩) ∨ (s=⟨3,1,0⟩ ∧ r=⟨3,3,0⟩) ∨ (r=⟨3,2,0⟩ ∧ s=⟨3,2,0⟩)
instance (r s):Decidable (classes r s):=by unfold classes;infer_instance
theorem trunc (t g v:Nat):min 3 (fringePay t g v)≤fringePay t g 3:=by unfold fringePay;split_ifs <;> omega
def classPool:List CRow:=[⟨2,0,0⟩,⟨2,0,1⟩,⟨2,1,0⟩,⟨2,1,1⟩,⟨2,2,0⟩,⟨2,2,1⟩,⟨2,3,0⟩,⟨3,0,0⟩,⟨3,0,1⟩,⟨3,1,0⟩,⟨3,2,0⟩,⟨3,3,0⟩,⟨4,0,0⟩,⟨4,0,1⟩,⟨4,1,0⟩,⟨5,0,0⟩,⟨5,0,1⟩,⟨5,1,0⟩,⟨6,0,0⟩,⟨6,0,1⟩,⟨6,1,0⟩]
theorem classify {r s:CRow} (hr:bounded r) (hs:bounded s) (ok:compatible r s):classes r s:=by
  have lbig (r s:CRow) (h:bounded s) (tot:r.t+s.t=6) (cover:4≤min r.t r.g+min s.t s.g):2≤r.t:=by
    obtain ⟨_,_,_,_,cut⟩:=h
    by_contra! low
    have small:s.g+s.b≤1:=by by_contra! big;have :=cut big;omega
    omega
  have member (v:CRow) (good:bounded v) (big:2≤v.t):v∈classPool:=by
    have original:=good
    obtain ⟨t6,g6,_,cut,_⟩:=good
    have b3:v.b≤3:=by have :=cut big;omega
    exact (by decide +kernel : ∀t g:Fin 7,∀b:Fin 4,2≤t.val → bounded ⟨t,g,b⟩ → (⟨t,g,b⟩:CRow)∈classPool)
      ⟨v.t,Nat.lt_succ_of_le t6⟩ ⟨v.g,Nat.lt_succ_of_le g6⟩ ⟨v.b,Nat.lt_succ_of_le b3⟩ big original
  exact (by decide +kernel : ∀r∈classPool,∀s∈classPool,compatible r s → classes r s)
    _ (member r hr (lbig r s hs ok.1 ok.2.1)) _ (member s hs (lbig s r hr (by rw [Nat.add_comm];exact ok.1)
      (by rw [Nat.add_comm];exact ok.2.1))) ok

theorem twoFree {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (enough:3≤(fringe K f c).card) (ij:i≠j) (two:freeFor K f c={i,j})
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (scarce:(actual K f c).y≤2):
    classes (back F i) (back F j) ∧ (actual K f c).y=2 ∧ 8≤(actual K f c).z ∧ (fringe K f c).card≤(actual K f c).w:=by
  classical
  let D:=actual K f c;let I:=back F i;let J:=back F j
  have cnt:=F.count ho;rw [two,Finset.sum_pair ij,k] at cnt
  have small (s) (sm:s∈freeFor K f c):bounded (back F s):=by
    have cut:=F.cuts ho pref s
    have ts:(F.group s).card≤(tagged f c).card:=Finset.card_le_card (Finset.filter_subset _ _)
    have gs:(G K f c s).card≤(tagged f c).card:=Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_left)
    have bs:(B K f c s).card≤(sameColor c).card:=by
      apply Finset.card_le_card;intro p pm
      exact mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp pm).1).1).1).1
    have size:(sameColor c).card=21:=(by decide : ∀d,(sameColor d).card=21) c
    rw [taggedCount ho,k] at ts gs;rw [size] at bs
    exact ⟨ts,gs,bs,cut⟩
  have marker:=cleanClientBudget F ho;rw [k,two,Finset.sum_pair ij] at marker
  have fc:=fringeDemand F ho pref;rw [two,Finset.sum_pair ij] at fc
  have ti:=trunc I.t I.g (v K f c i);have tj:=trunc J.t J.g (v K f c j)
  change (fringe K f c).card≤fringePay I.t I.g (v K f c i)+fringePay J.t J.g (v K f c j) at fc
  change 6≤min I.t I.g+min J.t J.g+D.y at marker
  change D.y≤2 at scarce
  have ok:compatible I J:=⟨cnt,by omega,by change 3≤fringePay I.t I.g 3+fringePay J.t J.g 3;omega⟩
  have cls:classes I J:=classify (small i (by simp [two])) (small j (by simp [two])) ok
  have freeb:(fringe K f c).card≤(∑s∈freeFor K f c,FreeRoute.b K f c s)+D.w:=by
    exact (FreeRoute.pureCover K ho pref c).2.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset pureSubsetFree) _)
  have cost:=F.totals ho pref;have zz:=cost.1
  rw [two,Finset.sum_pair ij] at zz freeb
  change I.t*I.g-min I.t I.g+(J.t*J.g-min J.t J.g)≤D.z at zz
  change (fringe K f c).card≤I.b+J.b+D.w at freeb
  have facts:min I.t I.g+min J.t J.g=4 ∧ I.t*I.g-min I.t I.g+(J.t*J.g-min J.t J.g)=8 ∧ I.b+J.b=0:=by
    rcases cls with ⟨left,right⟩|⟨right,left⟩|⟨left,right⟩ <;> rw [left,right] <;> decide
  rw [facts.1] at marker;rw [facts.2.1] at zz;rw [facts.2.2,Nat.zero_add] at freeb
  exact ⟨cls,show D.y=2 by omega,zz,freeb⟩
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.twoFree
