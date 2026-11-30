import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BackupLayers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
namespace Cached8101.Cross.BlockBudget.Bare16
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1300000
structure BRow where
  t:Nat
  g:Nat
  b:Nat
deriving DecidableEq,Repr
def loc (k u:Nat) (D:Caps) (v:BRow):Prop:=
  v.t≤k ∧ v.g≤k ∧ v.b≤u ∧ v.t≤v.g+D.y ∧ clear D 3 3 (max v.t v.g) v.b v.t v.g v.b
instance (k u D v):Decidable (loc k u D v):=by unfold loc;infer_instance
abbrev ez (v:BRow):=ce v.t v.g
abbrev xx (v:BRow):=v.t*v.b
def metric (kind:Nat) (v:BRow):Nat:=match kind with
 | 1=>if v.t<3 then 1 else 0
 | 2=>if 4≤v.t ∧ 1≤v.g then 1 else 0
 | 3=>if 2≤v.g ∧ 1≤v.b then v.t else 0
 | 4=>if 2≤v.g then v.t else if v.g=1 then v.t-1 else 0
 | _=>0
def goal (kind threshold val:Nat):Prop:=if kind=0 then False else if kind=1 then val=0 else threshold≤val
instance (kind th v):Decidable (goal kind th v):=by unfold goal;infer_instance
def rows (k u:Nat) (D:Caps) (t:Nat):List BRow:=(List.range (k+1)).flatMap fun g=>
  ((List.range (u+1)).filter (fun b=>decide (loc k u D ⟨t,g,b⟩))).map (⟨t,g,·⟩)
theorem hit {k u D v} (ok:loc k u D v):v∈rows k u D v.t:=by
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le ok.2.1),
    List.mem_map.mpr ⟨v.b,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le ok.2.2.1),decide_eq_true ok⟩,rfl⟩⟩
def mz (k:Nat) (D:Caps) (m t z:Nat):Bool:=
  if m=0 then decide (t=0) else (rows k 0 D t).any fun l=>decide (ez l≤z)
def run (k u:Nat) (D:Caps) (m kind th:Nat):Nat→Nat→Nat→Nat→Nat→Nat→Nat→Bool
 | 0,t,z,_,g,b,v=> decide (g=0 ∧ b=0 ∧ mz k D m t z=true → goal kind th v)
 | p+1,t,z,x,g,b,v=>(List.range (t+1)).all fun n=>(rows k u D n).all fun r=>
   if ez r≤z ∧ xx r≤x then run k u D m kind th p (t-r.t) (z-ez r) (x-xx r) (g-r.g) (b-r.b) (v+metric kind r) else true
abbrev mass (l:List BRow) (f:BRow→Nat):=(l.map f).sum
theorem sound {k u D m kind th} (L:List BRow) (l:BRow)
    (good:∀v∈L,loc k u D v) (mixed:loc k 0 D l) (empty:m=0 → l.t=0)
    {t z x g b v} (all:run k u D m kind th L.length t z x g b v=true)
    (tc:mass L BRow.t+l.t=t) (ze:mass L ez+ez l≤z) (xe:mass L xx≤x)
    (gs:g≤mass L BRow.g) (bs:b≤mass L BRow.b):goal kind th (v+mass L (metric kind)):=by
  induction L generalizing t z x g b v with
  | nil =>
    simp only [mass,List.map_nil,List.sum_nil,Nat.zero_add] at tc ze gs bs
    have mix:mz k D m t z=true:=by
      unfold mz;split
      · rename_i zero;exact decide_eq_true (tc.symm.trans (empty zero))
      · rw [←tc];exact List.any_eq_true.mpr ⟨l,hit mixed,decide_eq_true ze⟩
    have a:=of_decide_eq_true all
    simpa only [mass,List.map_nil,List.sum_nil,Nat.add_zero] using a ⟨by omega,by omega,mix⟩
  | cons r L ih =>
    simp only [mass,List.map_cons,List.sum_cons] at tc ze xe gs bs ⊢
    have h:=List.all_eq_true.mp (List.all_eq_true.mp all r.t (List.mem_range.mpr (by omega))) r (hit (good r (List.mem_cons_self ..)))
    rw [ite_eq_left (show ez r≤z ∧ xx r≤x by omega)] at h
    have rest:=ih (fun j jm=>good j (List.mem_cons_of_mem _ jm)) h (by unfold mass;omega) (by unfold mass;omega)
      (by unfold mass;omega) (by unfold mass;omega) (by unfold mass;omega)
    simpa only [mass,Nat.add_assoc] using rest
end Cached8101.Cross.BlockBudget.Bare16
#print axioms Cached8101.Cross.BlockBudget.Bare16.sound
