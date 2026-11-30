import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ActualRows
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1800000
@[simp] theorem side_ne_zero (v x y):sideKind v x y≠0:=(kindFacts v x y).1
@[simp] theorem side_ne_one (v x y):sideKind v x y≠1:=(kindFacts v x y).2.1
theorem countL (rev x y):
    (if sideKind rev x y=2 then (1:Int) else 0)=
      (if rev then rightTag y x else leftTag x y:Nat):=by
  cases rev <;> by_cases p:x=0 <;> by_cases q:y=0 <;> simp [sideKind,leftTag,rightTag,p,q]
theorem countR (rev x y):
    (if sideKind rev x y=3 then (1:Int) else 0)=
      (if rev then leftTag y x else rightTag x y:Nat):=by
  cases rev <;> by_cases p:x=0 <;> by_cases q:y=0 <;> simp [sideKind,leftTag,rightTag,p,q]
theorem countB (rev x y):
    (if sideKind rev x y=4 then (1:Int) else 0)=(if rev then pairTag y x else pairTag x y:Nat):=by
  cases rev <;> by_cases p:x=0 <;> by_cases q:y=0 <;> simp [sideKind,pairTag,p,q]
attribute [local irreducible] paired sideKind
theorem actualClassSum {K f c} (rev:Bool) {R:ProfileRoute K f c} (F:FreeRoute K f c R) (i:Fin 5):
  (deck F rev).total (costClass i)=
    (∑_s∈pureSigns K f c,if (0:Fin 5)=i then (1:Int) else 0)+
    (∑_s∈unpairedCoreSigns K f c,if (1:Fin 5)=i then (1:Int) else 0)+
    ∑s∈mixed K f c,if sideKind rev (h K f c s) (h K f (!c) s)=i then (1:Int) else 0:=rfl
theorem actualCounts {K f c d r e} (rev:Bool) {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f):
    ∀i,(deck F rev).total (costClass i)=(paramsOf K f c rev d r e).num i:=by
  have ext:=extraSize (c:=c) ho pref
  intro i;rw [actualClassSum]
  fin_cases i <;> cases rev <;>
    simp [paramsOf,Params.num,ext,countL,countR,countB,countTypes,mixed_swap, -Finset.sum_boole]
theorem positiveRows {L:Ledger} {m:Params} (rows:L.All (Local m))
    (cts:∀i,L.total (costClass i)=m.num i):L.All (fun s=>Local m s ∧ 0<m.num s.role):=by
  have charge (i) (s):0≤costClass i s:=by unfold costClass;split <;> decide
  have own (s:Atom):costClass s.role s=1:=by simp [costClass]
  have bound (i): (∑s∈L.P,costClass i (L.pu s))+(∑s∈L.X,costClass i (L.ex s))+
        (∑s∈L.M,costClass i (L.mi s))=m.num i:=cts i
  have a (i):0≤∑s∈L.P,costClass i (L.pu s):=Finset.sum_nonneg fun _ _=>charge ..;
  have b (i):0≤∑s∈L.X,costClass i (L.ex s):=Finset.sum_nonneg fun _ _=>charge ..;
  have e (i):0≤∑s∈L.M,costClass i (L.mi s):=Finset.sum_nonneg fun _ _=>charge ..;
  refine ⟨fun s sm=>⟨rows.1 s sm,?_⟩,fun s sm=>⟨rows.2.1 s sm,?_⟩,fun s sm=>⟨rows.2.2 s sm,?_⟩⟩
  · let j:=(L.pu s).role
    have pos:=Finset.single_le_sum (s:=L.P) (f:=fun q=>costClass j (L.pu q)) (fun _ _=>charge ..) sm
    rw [own] at pos;have:=b j;have:=e j;have:=bound j;change 0<m.num j;omega
  · let j:=(L.ex s).role
    have pos:=Finset.single_le_sum (s:=L.X) (f:=fun q=>costClass j (L.ex q)) (fun _ _=>charge ..) sm
    rw [own] at pos;have:=a j;have:=e j;have:=bound j;change 0<m.num j;omega
  · let j:=(L.mi s).role
    have pos:=Finset.single_le_sum (s:=L.M) (f:=fun q=>costClass j (L.mi q)) (fun _ _=>charge ..) sm
    rw [own] at pos;have:=a j;have:=b j;have:=bound j;change 0<m.num j;omega

theorem labelWidth {K f c} (ho:∀u,Owns K.A K.B u (f u)):
    (∑s∈labelsAll K f c,h K f c s)≤3*(paired f).card:=by
  classical
  let J:=labelsAll K f c;let T:=tagged f c
  have each (p) (pt:p∈T):(J.filter (fun s=>p∈vertices K.A K.B s)).card≤3:=by
    have own:f p∈positions K.A K.B p:=mem_positions.mpr (ho p).1
    have cap:=positions_card K.disjoint K.width p;have er:=Finset.card_erase_add_one own
    have incl:J.filter (fun s=>p∈vertices K.A K.B s)⊆(positions K.A K.B p).erase (f p):=by
      intro s sm;obtain ⟨sj,held⟩:=Finset.mem_filter.mp sm
      apply Finset.mem_erase.mpr;refine ⟨?_,mem_positions.mpr held⟩;rintro rfl
      rcases Finset.mem_union.mp sj with free|extra
      · exact memUnused.mp (Finset.mem_sdiff.mp free).1 p rfl
      · obtain ⟨q,qu,eq⟩:=Finset.mem_image.mp (show f p∈(fringe K f (!c)).image f from extra)
        have qc:color q=(!c):=(coreMem.mp (Finset.mem_sdiff.mp qu).1).1
        have pair:= (Finset.mem_filter.mp pt).2
        exact (Finset.mem_sdiff.mp qu).2 (Finset.mem_filter.mpr ⟨mem_sameColor.mpr qc,eq ▸ pair⟩)
    have h:=Finset.card_le_card incl;omega
  have held (s):h K f c s=∑p∈T,if p∈vertices K.A K.B s then 1 else 0:=by
    rw [Finset.sum_boole];change (T∩vertices K.A K.B s).card=_
    congr 1
  have sum:=Finset.sum_le_sum (s:=T) (fun p pt=>each p pt)
  simp only [Finset.sum_const,smul_eq_mul] at sum
  change (∑s∈J,_)≤_;simp_rw [held];rw [Finset.sum_comm]
  simp only [Finset.sum_boole];rw [←taggedCount ho c,Nat.mul_comm];exact sum
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.labelWidth
