import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Inspector
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Fast7
namespace Cached8101.Cross.BlockBudget.Owner19
theorem indexed {D:Caps} {t:Key} {numbers:List (Key×Nat)} {rows:List (Item×Item)}
    (check:rows.all (fastTest D (restrictTo D (numbers.map Prod.fst)))=true)
    (row:(t.r,t.s)∈rows) (o:ordered t.r t.s t.E) (l:light D.z (sigOf D t)) (ag:alignFit D t.r t.s)
    (u:legal t.E.u) (v:legal t.E.v) (w:legal t.E.w) (fit:ownerFit D t.r t.s t.E):∃i,(t,i)∈numbers:=by
  have one:fastTest D (restrictTo D (numbers.map Prod.fst)) (t.r,t.s)=true:=List.all_eq_true.mp check _ row
  have inside:t∈numbers.map Prod.fst:=listed (fromFast one ag u v w fit) o l
  obtain ⟨⟨p,i⟩,found,e⟩:=List.mem_map.mp inside
  exact ⟨i,(show p=t from e) ▸ found⟩
theorem indexed7 {D:Caps} {t:Key} {numbers:List (Key×Nat)} {rows:List (Item×Item)}
    (check:rows.all (fastTest7 D (restrictTo D (numbers.map Prod.fst)))=true)
    (row:(t.r,t.s)∈rows) (o:ordered t.r t.s t.E) (l:light D.z (sigOf D t)) (ag:alignFit D t.r t.s)
    (u:legal t.E.u) (v:legal t.E.v) (w:legal t.E.w) (fit:ownerFit D t.r t.s t.E):∃i,(t,i)∈numbers:=by
  have one:fastTest7 D (restrictTo D (numbers.map Prod.fst)) (t.r,t.s)=true:=List.all_eq_true.mp check _ row
  have inside:t∈numbers.map Prod.fst:=listed (fromFast7 one ag u v w fit) o l
  obtain ⟨⟨p,i⟩,found,e⟩:=List.mem_map.mp inside
  exact ⟨i,(show p=t from e) ▸ found⟩
theorem tableContradiction {L R:List (Key×Nat)} {V U:Nat→List (Three Site)} {l r:Key} {i j:Nat}
    {predicate: Key→Key→List (Three Site)→List (Three Site)→Bool}
    (no:L.all (fun a=>R.all fun b=> !predicate a.1 b.1 (V a.2) (U b.2))=true)
    (il:(l,i)∈L) (jr:(r,j)∈R) (yes:predicate l r (V i) (U j)=true):False:=by
  have h:R.all (fun b=> !predicate l b.1 (V i) (U b.2))=true:=List.all_eq_true.mp no _ il
  have bad:(!predicate l r (V i) (U j))=true:=List.all_eq_true.mp h _ jr
  rw [yes] at bad;exact Bool.noConfusion bad
end Cached8101.Cross.BlockBudget.Owner19
