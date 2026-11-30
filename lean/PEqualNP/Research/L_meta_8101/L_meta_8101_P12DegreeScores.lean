import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Assigned
namespace Cached8101.Cross
namespace Assigned
set_option maxHeartbeats 800000
variable {T M J} (D : Assigned T M J)
/-- A threshold of the actual degree sequence on one shore. -/
def lvl (h d : Nat) : Nat := if h≤d then 1 else 0
def mass (n a : Nat) := a*(n-1)
def rowScore (h n a : Nat) := a*lvl h (n-1)+(n-a)*lvl h 0
def colScore (h n a : Nat) := a*lvl h (a-1)+(n-a)*lvl h a
def high (A B : Finset V) (h : Nat) := ∑v∈A,lvl h (degree B v)
theorem massId {a n : Nat} (le:a≤n) : a*(n-1)=a*(a-1)+(n-a)*a:=by
  by_cases az:a=0
  · simp [az]
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [show a+d-1=(a-1)+d by omega,show a+d-a=d by omega,Nat.mul_add,Nat.mul_comm a d]
theorem massRow : (∑p∈T,D.rmin p)=∑s∈J,mass (D.n s) (D.a s):=by
  simpa only [rmin,mass,Nat.mul_zero,Nat.add_zero] using D.fold (fun s=>D.n s-1) (fun _=>0)
theorem massCol : (∑p∈T,D.cmin p)=∑s∈J,mass (D.n s) (D.a s):=by
  unfold mass
  rw [←Finset.sum_congr rfl (fun s (_:s∈J)=>(massId (D.le s)).symm)]
  exact D.fold (fun s=>D.a s-1) D.a
theorem ladder (h l d : Nat) (le:l≤d) : lvl h l≤lvl h d ∧ lvl h d+l≤lvl h l+d:=by
  unfold lvl; split <;> split <;> omega
theorem totals {α : Type} [DecidableEq α] (I : Finset α) (lo d : α→Nat) (le:∀x∈I,lo x≤d x) (h : Nat) :
    (∑x∈I,lvl h (lo x))≤(∑x∈I,lvl h (d x)) ∧
    (∑x∈I,lvl h (d x))+(∑x∈I,lo x)≤(∑x∈I,lvl h (lo x))+(∑x∈I,d x):=by
  refine ⟨Finset.sum_le_sum (fun x xm=>(ladder h _ _ (le x xm)).1),?_⟩
  simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=I) (fun x xm=>(ladder h _ _ (le x xm)).2)
theorem scores (h : Nat) :
    let E:=∑s∈J,mass (D.n s) (D.a s)
    let r:=∑s∈J,rowScore h (D.n s) (D.a s)
    let b:=∑s∈J,colScore h (D.n s) (D.a s)
    r≤high T M h ∧ high T M h+E≤r+edges T M ∧
    b≤high M T h ∧ high M T h+E≤b+edges T M ∧ E≤edges T M:=by
  classical
  have x:=totals T D.rmin (degree M) D.rowMin h
  have y:=totals T D.cmin (fun p=>degree T (D.mate p)) D.colMin h
  have img (g:V→Nat) : (∑p∈T,g (D.mate p))=∑m∈M,g m:=by
    have eq:=Finset.sum_image (f:=g) D.inj
    exact eq.symm.trans (congrArg (fun X:Finset V=>∑m∈X,g m) D.onto)
  have rr : (∑p∈T,lvl h (D.rmin p))=∑s∈J,rowScore h (D.n s) (D.a s):=by
    simpa only [rmin,apply_ite (lvl h),rowScore] using
      D.fold (fun s=>lvl h (D.n s-1)) (fun _=>lvl h 0)
  have bb : (∑p∈T,lvl h (D.cmin p))=∑s∈J,colScore h (D.n s) (D.a s):=by
    simpa only [cmin,apply_ite (lvl h),colScore] using
      D.fold (fun s=>lvl h (D.a s-1)) (fun s=>lvl h (D.a s))
  have dc:=img (degree T); have ic:=img (fun p=>lvl h (degree T p))
  rw [rr,D.massRow] at x; rw [bb,D.massCol,dc,ic] at y
  change _≤high T M h ∧ high T M h+_≤_+edges M T at x
  rw [symmetric M T] at x
  have ec:=Finset.sum_le_sum (s:=T) D.rowMin
  rw [D.massRow] at ec
  change _≤edges M T at ec
  rw [symmetric M T] at ec
  exact ⟨x.1,x.2,y.1,y.2,ec⟩
end Assigned
end Cached8101.Cross
#print axioms Cached8101.Cross.Assigned.scores
