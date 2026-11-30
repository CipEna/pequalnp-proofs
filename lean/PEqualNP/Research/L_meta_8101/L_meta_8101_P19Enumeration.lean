import PEqualNP.Research.L_meta_8101.L_meta_8101_P19DegreeWindow
namespace Cached8101.Cross.BlockBudget.Owner19
set_option maxHeartbeats 1600000
def pool:List Owner:=[⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨0,3⟩,⟨0,4⟩,⟨0,5⟩,⟨0,6⟩,
  ⟨1,1⟩,⟨1,2⟩,⟨1,3⟩,⟨1,4⟩,⟨1,5⟩,⟨1,6⟩,⟨2,2⟩,⟨2,3⟩,⟨3,3⟩]
theorem inPool {u:Owner} (valid:legal u):u∈pool:=by
  obtain ⟨n,h⟩:=u
  obtain ⟨n3,nh,h6,more⟩:=valid
  exact (by decide +kernel : ∀n:Fin 4,∀h:Fin 7,legal ⟨n,h⟩ → (⟨n.val,h.val⟩:Owner)∈pool)
    ⟨n,Nat.lt_succ_of_le n3⟩ ⟨h,Nat.lt_succ_of_le h6⟩ ⟨n3,nh,h6,more⟩
def eligible (n e:Nat):List Owner:=pool.filter fun o=> decide (o.n≤n ∧ en o.n o.h≤e)
def lastOwner (n e:Nat):List Owner:=pool.filter fun o=>decide (o.n=n ∧ en o.n o.h≤e)
def catalog (n e:Nat):List Extras:=(eligible n e).flatMap fun u=>
  (eligible (n-u.n) (e-en u.n u.h)).flatMap fun v=>
    (lastOwner (n-u.n-v.n) (e-en u.n u.h-en v.n v.h)).map fun w=>⟨u,v,w⟩
theorem inCatalog {n e E} (ul:legal E.u) (vl:legal E.v) (wl:legal E.w)
    (num:E.total Owner.n=n) (energy:E.total (fun o=>en o.n o.h)≤e):E∈catalog n e:=by
  obtain ⟨u,v,w⟩:=E
  change u.n+v.n+w.n=n at num;change en u.n u.h+en v.n v.h+en w.n w.h≤e at energy
  unfold catalog
  apply List.mem_flatMap.mpr;refine ⟨u,List.mem_filter.mpr ⟨inPool ul,?_⟩,?_⟩
  · apply decide_eq_true;constructor <;> omega
  apply List.mem_flatMap.mpr;refine ⟨v,List.mem_filter.mpr ⟨inPool vl,?_⟩,?_⟩
  · apply decide_eq_true;constructor <;> omega
  apply List.mem_map.mpr;refine ⟨w,List.mem_filter.mpr ⟨inPool wl,?_⟩,rfl⟩
  apply decide_eq_true;constructor <;> omega
def configs (D:Caps) (r s:Item):List Extras:=catalog (6-(r.n+s.n)) (D.z-(en r.n r.h+en s.n s.h))
theorem configured {D r s E} (ul:legal E.u) (vl:legal E.v) (wl:legal E.w) (ok:ownerFit D r s E):
    E∈configs D r s:=by
  obtain ⟨num,energy,_⟩:=ok;apply inCatalog ul vl wl <;> omega
/-- The expensive eligibility checks are skipped when the conclusion already holds. -/
def testWith (D:Caps) (out:Item→Item→Extras→Bool) (p:Item×Item):Bool:=
  !decide (alignFit D p.1 p.2) || (configs D p.1 p.2).all fun E=>
    out p.1 p.2 E || !decide (ownerFit D p.1 p.2 E)
theorem fromTest {D out r s E} (test:testWith D out (r,s)=true) (ag:alignFit D r s)
    (u:legal E.u) (v:legal E.v) (w:legal E.w) (fit:ownerFit D r s E):out r s E=true:=by
  simp only [testWith,decide_eq_true ag,Bool.not_true,Bool.false_or,List.all_eq_true] at test
  have res:=test E (configured u v w fit)
  simpa only [decide_eq_true fit,Bool.not_true,Bool.or_false] using res

def ruledOut (r s:Item) (E:Extras):Bool:=decide (¬starRoom ⟨6,3,5,2⟩ r s E)
def needsStar (r s:Item) (E:Extras):Bool:=
  decide (within ⟨6,5,3,2⟩ r s E → 1 ≤ incoming ⟨6,5,3,2⟩ r s 3)
end Cached8101.Cross.BlockBudget.Owner19
